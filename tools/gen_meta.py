"""Write formalization/<Namespace>-<last>.yaml (formalization.yaml v0.4) for each catalog entry.

Usage: python -X utf8 tools/gen_meta.py <this repo>

formalization/ is wiped and rewritten: change catalog.toml, not the YAML.
"""
import pathlib
import shutil
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from catalog import load, mod_path  # noqa: E402

SCHEMA = "https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/formalization.schema.json"


MODELS = {"Claude Opus 5.5": "Claude Opus 5.5 (claude-opus-5-5)", "Claude Opus 5.6": "Claude Opus 5.6 (claude-opus-5-6)"}
# meta.written_proof: did the prover get the source's written proof? (sentence for the source, for the prompt)
WRITTEN = {
    "no": ("The written proof was not supplied.", "No informal proof or paper was supplied."),
    "yes": ("The prover was also given the written proof.",
            "The source's written proof was supplied as a file; no paper was."),
    "later": ("The prover was also given the written proof in its later sessions.",
              "The source's written proof was supplied as a file in the later sessions only; no paper was."),
}


def q(s):
    return '"' + s.replace('\\', '\\\\').replace('"', '\\"') + '"'


def block(s, indent):
    pad = " " * indent
    words, lines, cur = s.split(), [], ""
    for w in words:
        if len(cur) + len(w) + 1 > 92 - indent and cur:
            lines.append(cur)
            cur = w
        else:
            cur = f"{cur} {w}".strip()
    lines.append(cur)
    return ">-\n" + "\n".join(pad + l for l in lines)


def entry_yaml(fc, e):
    m, pap, rev, prior = e["meta"], e["meta"]["paper"], e.get("review"), e.get("prior")
    decl, challenge = e["decl"], mod_path(e["challenge_mod"])
    authors = "\n".join(f"      - {q(a)}" for a in pap["authors"])
    authors = f"    authors:\n{authors}\n" if pap["authors"] else ""
    note = ("The Lean proof was written by an AI prover from the formal statement alone. "
            + (rev["source_note"] if rev else "It has not been compared step by step with the source's argument.")
            + pap.get("note_extra", ""))
    divergences = rev["divergences"] if rev else (
        "None in the Lean statement relative to Formal Conjectures, which is copied verbatim. The "
        "statement has not yet been checked line by line against the cited source.")
    review_notes = ("Automated checks: the harness verifier, a kernel replay, a re-check from a fresh "
                    "clone, and this repository's build and Comparator run. "
                    + (rev["notes"] if rev else "The statement has not been reviewed against the source. No human review yet."))
    revision = ("The first call's proof failed to compile; the harness returned Lean's errors and the "
                "second call's revision was accepted." if m["calls"] == 2 else
                "The first call's proof was accepted.")
    editor = ("    contributors:\n      - name: \"Thomas Bloom\"\n        role: \"editor of the Erdős Problems website\"\n"
              if "erdosproblems.com" in e["problem_url"] else "")
    prior_yaml = (f"""  - id: "{prior['url']}"
    relationship: independent
    note: {block(f"An earlier AI-produced proof of the same Formal Conjectures declaration, merged into {prior['repo']} on {prior['date']} (PR #{prior['pr']}). The proof here was found independently, by a model with no tool or web access, and does not use it.", 6)}
""" if prior else "")
    return f"""# yaml-language-server: $schema={SCHEMA}
version: "v0.4"

project:
  name: {q(m['name'])}
  description: {block(m['description'], 4)}
  authors:
    - "Jaaaayden"
  license: "Apache-2.0"
  responsible_maintainers:
    - "Jaaaayden"

classification:
  arxiv: [{', '.join(m['arxiv'])}]
  msc2020: [{', '.join(m['msc'])}]

sources:
  - title: {q(pap['title'])}
{authors}    type: {q(pap['type'])}
    location: {q(pap['location'])}
    relationship: independently-proves
    note: {block(note, 6)}
    author_endorsement: {pap['endorsement']}
  - title: "{e['problem_label'][0].upper() + e['problem_label'][1:]}"
    type: "web page"
    id: "{e['problem_url']}"
    location: "{e['problem_url']}"
    relationship: background
{editor}    author_endorsement: n/a

related_formalizations:
  - id: "{fc['url']}/blob/{fc['commit']}/{e['fc_file']}"
    relationship: other
    note: {block(f"Formal Conjectures states {decl} with a sorry proof and marks it research solved with no formal proof. {challenge} copies that statement and its definitions verbatim, without the category attributes.", 6)}
{prior_yaml}
status:
  scope: {block(f"Complete proof of the single compared theorem {decl}, exactly as stated in Formal Conjectures. Other parts and variants of {e['problem_label']} are outside this submission.", 4)}
  sorry_count: 0
  sorry_in_definitions: 0
  axioms: [propext, Classical.choice, Quot.sound]

automation:
  methods:
    - method: autonomous
      models: ["Claude Opus 5.5 (claude-opus-5-5)"]
      framework: "harness-lean-verification, a private proving harness"
      tool_setup: {block(f"Each model call had no tools. The harness sent the Formal Conjectures file and asked for a complete proof, compiled the reply against a locked copy of the statement, returned Lean's errors for at most one revision, and suggested Mathlib names for unknown identifiers. {revision} Acceptance required the locked statement, standard axioms only, and a kernel replay of every new declaration in a separate process.", 8)}
      cost:
        wall_time: "{m['calls']} model call{'s' if m['calls'] > 1 else ''}, about {m['minutes']} minutes of model time"
        spend_usd: "subscription-based (about ${m['usd']:.2f} at API prices)"
        hardware: "local machine (Lean in WSL), model via subscription"
      prompting_notes: "Statement-only prompt; no informal proof or paper was supplied."
    - method: agent
      models: ["Claude Opus 5.5 (claude-opus-5-5)"]
      framework: "Claude Code"
      tool_setup: {block("Ported the accepted proof from the Formal Conjectures toolchain (Lean v4.33.1) to Lean v4.35.0-rc2 and its Mathlib, and packaged it in this repository.", 8)}
      prompting_notes: "The human asked for the verified proofs to be packaged in Palomar's layout."
  spend_usd: "subscription-based"
  notes: {block("A human chose the problem set (Formal Conjectures statements marked research solved with no formal proof), ran the harness and requested this packaging. No human wrote proof code.", 4)}

fidelity:
  divergences: {block(divergences, 4)}

review:
  status: "{'agent-reviewed' if rev else 'self-assessed'}"
  reviewers:
    - "{'a separate Claude Opus 5.5 agent' if rev else 'none'}"
  notes: {block(review_notes, 4)}

alignment:
  namespace: {e['namespace']}
  statements:
    - source: {q(m['informal'])}
      lean: {decl}
      module: {e['solution_mod']}
      status: proved
      note: "Statement and definitions as in Formal Conjectures; see {challenge}."

acknowledgements: {block("Formal Conjectures (statements and definitions, Apache-2.0); Mathlib; the Palomar template.", 2)}
"""


def external_yaml(src, e):
    """An entry whose statement is not from Formal Conjectures (catalog field `source`)."""
    m, pap, rev, origin = e["meta"], e["meta"]["paper"], e.get("review"), e["meta"].get("origin")
    decl, challenge = e["decl"], mod_path(e["challenge_mod"])
    authors = "\n".join(f"      - {q(a)}" for a in pap["authors"])
    authors = f"    authors:\n{authors}\n" if pap["authors"] else ""
    note = ("The Lean proof was written by an AI prover from the formal statement and its definitions. "
            + WRITTEN[m.get("written_proof", "no")][0] + " "
            + (rev["source_note"] if rev else "It has not been compared step by step with the source's argument."))
    origin_yaml = (f"""  - title: {q(origin['title'])}
    type: "paper"
    location: "{origin['url']}"
    relationship: background
    author_endorsement: not-contacted
""" if origin else "")
    divergences = rev["divergences"] if rev else (
        f"None in the Lean statement relative to {src['name']}, which is copied with its definitions. The "
        "statement has not yet been checked line by line against the cited source.")
    pr = e.get("upstream_pr")
    status = (f"This proof was merged there in pull request #{pr} ({src['url']}/pull/{pr})."
              if pr else src["status_note"])
    prior = e.get("prior")
    prior_yaml = (f"""  - id: {q(prior['url'])}
    relationship: independent
    note: {block(f"An earlier Lean proof, {prior['date']}, in {prior['repo']}. {prior.get('note', '')}", 6)}
""" if prior else "")
    models = "[" + ", ".join(q(MODELS[x]) for x in e.get("models", ["Claude Opus 5.5"])) + "]"
    review_notes = (("Automated checks: the harness verifier, a kernel replay, a re-check, the checker of "
                     "solved-conjectures, and this repository's build and Comparator run. " if pr else
                     "Automated checks: the harness verifier, a kernel replay, a re-check from a fresh "
                     "clone, and this repository's build and Comparator run. ")
                    + (rev["notes"] if rev else "The statement has not been reviewed against the source. No human review yet."))
    sessions, limit = m["sessions"], m.get("session_minutes", 30)
    setup = (f"The prover worked in {'one session' if sessions == 1 else f'{sessions} sessions'} of at most "
             f"{limit} minutes inside a workspace, through the harness's tools only: a check tool that "
             "compiles its proof file as the grader assembles it, a scratch tool for throwaway Lean code, a "
             "search over Mathlib names, file tools for the workspace, and a Python tool in a sandbox "
             "without network access. It had no shell and no web access. "
             + (m["run_note"] + " " if m.get("run_note") else "")
             + "After each session the harness's verifier graded the proof file: the locked statement, "
               "standard axioms only, and a kernel replay of every new declaration in a separate process.")
    return f"""# yaml-language-server: $schema={SCHEMA}
version: "v0.4"

project:
  name: {q(m['name'])}
  description: {block(m['description'], 4)}
  authors:
    - "Jaaaayden"
  license: "Apache-2.0"
  responsible_maintainers:
    - "Jaaaayden"

classification:
  arxiv: [{', '.join(m['arxiv'])}]
  msc2020: [{', '.join(m['msc'])}]

sources:
  - title: {q(pap['title'])}
{authors}    type: {q(pap['type'])}
    location: {q(pap['location'])}
    relationship: independently-proves
    note: {block(note, 6)}
    author_endorsement: {pap['endorsement']}
{origin_yaml}  - title: {q(e['problem_label'][0].upper() + e['problem_label'][1:])}
    type: "web page"
    id: "{e['problem_url']}"
    location: "{e['problem_url']}"
    relationship: background
    author_endorsement: n/a

related_formalizations:
  - id: "{e['statement_url']}"
    relationship: other
    note: {block(f"{src['name']} states {decl} with a sorry proof. {status} {challenge} copies that statement and the definition modules it uses, with only their import lines removed.", 6)}
{prior_yaml}
status:
  scope: {block(f"Complete proof of the single compared theorem {decl}, exactly as stated in {src['name']}. Other statements about the same result are outside this submission.", 4)}
  sorry_count: 0
  sorry_in_definitions: 0
  axioms: [propext, Classical.choice, Quot.sound]

automation:
  methods:
    - method: autonomous
      models: {models}
      framework: "harness-lean-verification, a private proving harness"
      tool_setup: {block(setup, 8)}
      cost:
        wall_time: "{sessions} session{'s' if sessions > 1 else ''}, about {m['minutes']} minute{'s' if m['minutes'] > 1 else ''} of model time, {m['tool_calls']} tool calls"
        spend_usd: "subscription-based (about ${m['usd']:.2f} at API prices)"
        hardware: "{'Lean on a local machine and a remote server' if pr else 'local machine (Lean in WSL)'}, model via subscription"
      prompting_notes: {q("The prompt gave the statement and its definitions. " + WRITTEN[m.get("written_proof", "no")][1])}
    - method: agent
      models: ["{'Claude Opus 5.6 (claude-opus-5-6)' if pr else 'Claude Fable 5.2 (claude-fable-5-2)'}"]
      framework: "Claude Code"
      tool_setup: {block("Ported the accepted proof from the harness's toolchain (Lean v4.33.1) to Lean v4.35.0-rc2 and its Mathlib, and packaged it in this repository.", 8)}
      prompting_notes: "The human asked for the verified proofs to be added to this repository."
  spend_usd: "subscription-based"
  notes: {block("A human chose the statement sources, ran the harness and requested this packaging. No human wrote proof code.", 4)}

fidelity:
  divergences: {block(divergences, 4)}

review:
  status: "{'agent-reviewed' if rev else 'self-assessed'}"
  reviewers:
    - "{('a separate Claude Opus agent' if pr else 'a separate Claude Opus 5.5 agent') if rev else 'none'}"
  notes: {block(review_notes, 4)}

alignment:
  namespace: {e['namespace']}
  statements:
    - source: {q(m['informal'])}
      lean: {decl}
      module: {e['solution_mod']}
      status: proved
      note: "Statement and definitions as in {src['name']}; see {challenge}."

acknowledgements: {block(f"{src['name']} (statements and definitions, {src['license']}); Mathlib; the Palomar template.", 2)}
"""


def main(out: pathlib.Path):
    fc, entries = load(out)
    shutil.rmtree(out / "formalization", ignore_errors=True)
    (out / "formalization").mkdir()
    for e in entries:
        text = external_yaml(fc["sources"][e["source"]], e) if e.get("source") else entry_yaml(fc, e)
        (out / "formalization" / f"{e['stem']}.yaml").write_text(text, encoding="utf-8", newline="\n")
    print(f"wrote {len(entries)} formalization files")


if __name__ == "__main__":
    main(pathlib.Path(sys.argv[1]))
