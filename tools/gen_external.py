"""Generate the files of catalog entries whose statement is not from Formal Conjectures.

Such an entry has `source = "<key>"`, naming a `[sources.<key>]` table in catalog.toml, and
`def_modules`, the definition modules its statement needs in dependency order. Those modules are
kept verbatim under `sources/<key>/`, as `.lean.txt` so that tools which scan for Lean files skip them. Differences from a Formal Conjectures entry:

  Challenge/…            the definition modules with only their `import` lines removed, each in its
                         own `section`, then the statement as the harness received it.
  ErdosLeanProofs/…/Defs.lean   the same definition text, for the proof to import.
  ErdosLeanProofs/…      the harness's file from the statement to the end, as written; only the
                         final theorem is renamed `<name>_proof`. `wrap = "<Namespace>"` puts it in
                         a namespace of its own, for two proofs that share helper names.
  Solution/…             the statement again, proved by `exact <name>_proof <explicit arguments>`.
"""
import json
import pathlib
import re

from catalog import mod_path

OWN_HEADER = """/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.5 in an automated proving harness; see README.md.
Definitions copied from {name} ({license}).
-/"""

OPENERS = re.compile(r"(?:noncomputable\s+|public\s+)*(namespace|section|mutual)\b\s*([\w.«»']*)")
END = re.compile(r"end(?:\s+([\w.«»']+))?\s*(?:--.*)?$")


def unclosed(lines):
    """The `namespace`, `section` and `mutual` blocks these lines open and do not close."""
    stack = []
    for line in lines:
        s = line.strip()
        if m := OPENERS.match(s):
            stack.append(m.group(2))
        elif END.match(s) and stack:
            stack.pop()
    return stack


def closers(lines):
    return "".join(f"end {name}".rstrip() + "\n" for name in reversed(unclosed(lines)))


def trim(lines):
    lines = list(lines)
    while lines and not lines[0].strip():
        lines.pop(0)
    while lines and not lines[-1].strip():
        lines.pop()
    return lines


def doc_start(lines, start):
    """Index where the declaration at `start` begins, counting attribute lines and a docstring."""
    i = start - 1
    while i >= 0 and lines[i].startswith("@["):
        i -= 1
    if i >= 0 and lines[i].rstrip().endswith("-/"):
        while not lines[i].lstrip().startswith("/--"):
            i -= 1
        return i
    return i + 1


def parts(lines):
    """Split a harness proof file: header comment, preamble, statement, and everything after it."""
    imports = [i for i, l in enumerate(lines) if l.startswith("import ")]
    ref = next(i for i, l in enumerate(lines) if l.startswith("theorem") and "__harness_ref_" in l)
    ref_end = next(i for i in range(ref, len(lines)) if lines[i].rstrip().endswith(":= by sorry"))
    stop = next(i for i in range(ref_end, len(lines)) if lines[i].startswith("set_option pp.all true in"))
    first = doc_start(lines, ref)
    target = lines[ref].split()[1].replace("__harness_ref_", "")
    stmt = "\n".join(lines[ref:ref_end + 1]).replace("__harness_ref_", "", 1)
    stmt = stmt[len("theorem "):-len(" := by sorry")]
    body = trim(lines[ref_end + 1:stop])
    assert not any("__harness_ref_" in l for l in body), target
    return dict(head=trim(lines[:imports[0]]), pre=trim(lines[imports[-1] + 1:first]),
                doc=lines[first:ref], stmt=stmt, target=target, body=body)


def explicit_args(stmt):
    """Names bound by the statement's top-level `( … )` binders, in order."""
    i = len(stmt.split(None, 1)[0])
    names, depth, start = [], 0, 0
    while i < len(stmt):
        c = stmt[i]
        if c in "([{⦃":
            if depth == 0:
                start = i
            depth += 1
        elif c in ")]}⦄":
            depth -= 1
            if depth == 0 and stmt[start] == "(":
                names += stmt[start + 1:i].split(":", 1)[0].split()
        elif c == ":" and depth == 0:
            break
        i += 1
    return names


def apply_fixes(text, fixes, what):
    for fix in fixes:
        hits = text.count(fix["old"])
        assert hits == fix.get("count", 1), (what, fix["old"], hits)
        text = text.replace(fix["old"], fix["new"])
    return text


def defs_text(out, src, modules, fixes):
    blocks = []
    for module in modules:
        text = (out / src["dir"] / (mod_path(module) + ".txt")).read_text(encoding="utf-8")
        lines = trim(l for l in text.splitlines() if not l.startswith("import "))
        body = apply_fixes("\n".join(lines), [f for f in fixes if f["module"] == module], module)
        blocks.append(f"-- ---- {module}: copied, `import` lines removed ----\nsection\n\n{body}\n\nend\n")
    return "\n".join(blocks)


def generate(harness: pathlib.Path, out: pathlib.Path, entries, sources, write):
    """Write every entry that has a `source`; return {namespace: [definition modules]}."""
    namespaces = {}
    for e in entries:
        if not e.get("source"):
            continue
        src = sources[e["source"]]
        fixes = e.get("def_fixes", [])
        mods = namespaces.setdefault(e["namespace"], dict(src=src, mods=[], fixes=[]))
        assert mods["src"] is src, f"{e['decl']}: namespace shared between two sources"
        mods["mods"] += [m for m in e["def_modules"] if m not in mods["mods"]]
        mods["fixes"] += [f for f in fixes if f not in mods["fixes"]]

        p = parts((harness / e["harness_proof"]).read_text(encoding="utf-8").splitlines())
        target, proof_name = p["target"], p["target"] + "_proof"
        assert (target if "." in target else f"{e['namespace']}.{target}").endswith(e["local"]), (e["decl"], target)
        head = "\n".join(p["head"]) + "\n\n" if p["head"] else ""
        pre = "\n".join(p["pre"]) + "\n"
        doc = "".join(l + "\n" for l in p["doc"])
        header = "/-\n" + src["notice"].format(**src).strip("\n") + "\n-/"
        own = OWN_HEADER.format(**src)
        challenge, solution = mod_path(e["challenge_mod"]), mod_path(e["solution_mod"])
        files = ", ".join(f"`{src['prefix']}/{mod_path(m)}`" for m in e["def_modules"])

        write(challenge, f"""{header}
module

public import Mathlib

/-!
# {e['title']}

This is the statement a reader audits. It is `{e['decl']}` as
[{src['name']}]({e['statement_url']}) states it. The definition modules it uses
({files}) are copied here with only their `import` lines removed, so that this file imports only
Mathlib. The proof is in `{solution}`; Comparator checks that it proves exactly this statement
using only the standard axioms.
-/

@[expose] public section

{defs_text(out, src, e['def_modules'], fixes)}
{head}{pre}
{doc}theorem {p['stmt']} := by
  sorry

{closers(p['pre'])}""")

        final = [i for i, l in enumerate(p["body"]) if re.match(rf"theorem {re.escape(target)}(\s|$)", l)]
        assert len(final) == 1, (e["decl"], "final theorem found", len(final))
        body = list(p["body"])
        body[final[0]] = body[final[0]].replace(f"theorem {target}", f"theorem {proof_name}", 1)
        body_text = apply_fixes("\n".join(body) + "\n", e["port_fixes"], e["decl"])
        wrap = e.get("wrap")
        write(mod_path(e["proof_mod"]), f"""{own}
module

public import {e['defs_mod']}

/-!
Proof of `{e['decl']}`, as the harness's prover wrote it; the final theorem is renamed
`{proof_name}`{f' and the file is put in the namespace `{wrap}`' if wrap else ''}.
-/

public section

{pre}
{f'namespace {wrap}' + chr(10) + chr(10) if wrap else ''}{body_text}
{closers(p['body'])}{f'end {wrap}' + chr(10) if wrap else ''}{closers(p['pre'])}""")

        call = " ".join([(f"{wrap}." if wrap else "") + proof_name, *explicit_args(p["stmt"])])
        write(solution, f"""{own}
module

public import {e['proof_mod']}

/-!
# Proved: {e['title']}

Restates the theorem of `{challenge}` (this module does not import it) and proves it
with `{proof_name}`.
-/

public section

{pre}
{doc}theorem {p['stmt']} := by
  exact {call}

{closers(p['pre'])}""")

        write(f"comparator/{e['stem']}.json", json.dumps({
            "challenge_module": e["challenge_mod"],
            "solution_module": e["solution_mod"],
            "theorem_names": [e["decl"]],
            "definition_names": [],
            "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        }, indent=2) + "\n")

    for ns, n in namespaces.items():
        src = n["src"]
        header = "/-\n" + src["notice"].format(**src).strip("\n") + "\n-/"
        write(mod_path(f"ErdosLeanProofs.{ns}.Defs"), f"""{header}
module

public import Mathlib

/-! Definitions used by the `{ns}` Challenge files: the same text as in them. -/

@[expose] public section

{defs_text(out, src, n['mods'], n['fixes'])}""")
    return namespaces
