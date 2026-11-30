"""Write formalization/erdosN.yaml (formalization.yaml v0.4) for each problem."""
import pathlib
import sys

OUT = pathlib.Path(sys.argv[1])
FC = "https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb"
SCHEMA = "https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/formalization.schema.json"

P = {
    "12": dict(
        decl="erdos_12.variants.erdos_sarkozy_density_0",
        name="Erdős Problem 12: sets without a | b + c have natural density zero",
        description=(
            "A Lean proof that every infinite set A of natural numbers with no distinct a, b, c in A "
            "satisfying a | b + c and b, c > a has natural density 0. This is the theorem of Erdős and "
            "Sárközy recorded as a solved variant of Erdős problem 12, whose main questions remain open."),
        arxiv=["math.NT"], msc=["11B05", "11B75"],
        paper=dict(title="On the divisibility properties of sequences of integers",
                   authors=["Paul Erdős", "András Sárközy"], type="paper",
                   location="Proc. London Math. Soc. (3) (1970), 97–101", endorsement="not-contacted"),
        informal="If A is infinite and no distinct a, b, c in A have a | b + c with b, c > a, then A has natural density 0.",
        calls=2, minutes=26, usd=3.64),
    "357": dict(
        decl="erdos_357.variants.infinite_set_lower_density",
        name="Erdős Problem 357: distinct consecutive sums force lower density zero",
        description=(
            "A Lean proof that a strictly increasing sequence of natural numbers whose sums of "
            "consecutive terms are all distinct has lower density 0. Formal Conjectures records this "
            "as a solved variant of Erdős problem 357; whether such a sequence must have density 0 is open."),
        arxiv=["math.NT"], msc=["11B05", "11B75"],
        paper=dict(title="On consecutive sums in sequences", authors=["Norbert Hegyvári"], type="paper",
                   location="Acta Math. Hungar. (1986), 193–200", endorsement="not-contacted",
                   note_extra=" Formal Conjectures cites this paper for problem 357; which source first proved this variant has not been checked."),
        informal="If A is infinite and all finite sums of consecutive terms of A are distinct, then A has lower density 0.",
        calls=1, minutes=10, usd=1.50),
    "413": dict(
        decl="erdos_413.variants.bigOmega_largest_barrier_lt_100k",
        name="Erdős Problem 413: the largest Ω-barrier below 10^5 is 99840",
        description=(
            "A Lean proof, by kernel-checked computation without native_decide, that 99840 is the largest "
            "n below 100000 with m + Ω(m) ≤ n for every m < n, where Ω counts prime factors with "
            "multiplicity. This is Selfridge's computation recorded under Erdős problem 413."),
        arxiv=["math.NT"], msc=["11A25", "11Y55"],
        paper=dict(title="Erdős problem 413 (Selfridge's computation of Ω-barriers)", authors=[],
                   type="web page", location="https://www.erdosproblems.com/413", endorsement="n/a",
                   note_extra=" The problem page reports Selfridge's computation; the original source of the computation has not been located."),
        informal="The largest Ω-barrier below 10^5 is 99840.",
        calls=1, minutes=12, usd=1.72),
    "627": dict(
        decl="erdos_627.variants.lower",
        name="Erdős Problem 627: Erdős's lower bound for the maximum ratio χ/ω",
        description=(
            "A Lean proof of Erdős's 1967 lower bound: the maximum of χ(G)/ω(G) over graphs on n vertices "
            "is at least (1/4 − ε) n / (log₂ n)² for every ε > 0 and all large n. The proof is the counting "
            "form of Erdős's random-graph argument. Whether the normalised ratio has a limit (problem 627) is open."),
        arxiv=["math.CO"], msc=["05C15", "05C69", "05D40"],
        paper=dict(title="Some remarks on chromatic graphs", authors=["Paul Erdős"], type="paper",
                   location="Colloq. Math. (1967), 253–256", endorsement="n/a",
                   note_extra=" The Lean proof uses the counting (first-moment) form of the random-graph argument."),
        informal="For every ε > 0 and all large n, f(n) ≥ (1/4 − ε) n / (log₂ n)², where f(n) is the maximum of χ(G)/ω(G) over graphs on n vertices.",
        calls=2, minutes=13, usd=2.05),
    "856": dict(
        decl="erdos_856.variants.erdos_upper",
        name="Erdős Problem 856: Erdős's upper bound for lcm-pattern-free harmonic sums",
        description=(
            "A Lean proof of the bound f_k(N) ≪ log N / log log N for each k ≥ 3, which Erdős's 1970 "
            "argument gives (he states f_k(N) = o(log N)), where f_k(N) is "
            "the largest harmonic sum of a set A ⊆ {1, …, N} with no k distinct elements sharing the same "
            "pairwise least common multiple. The exact order of f_k(N) is the subject of Erdős problem 856."),
        arxiv=["math.NT"], msc=["11B75", "11A05"],
        paper=dict(title="Some extremal problems in combinatorial number theory", authors=["Paul Erdős"],
                   type="paper", location="Mathematical Essays Dedicated to A. J. Macintyre (1970), 123–133, p. 127",
                   endorsement="n/a"),
        informal="For each k ≥ 3 there is C > 0 with f_k(N) ≤ C log N / log log N for all large N.",
        calls=1, minutes=14, usd=2.04),
}


# Earlier proofs of the same Formal Conjectures declarations in lefttosolve2/open-math-agents:
# (first commit, merge date, PR number).
OMA = {
    "12": ("390f1d0ddbd1aae9fb694cd62e88932ae628da6f", "2026-11-27", 2761),
    "357": ("978df88f7644f9b52ee54b524fc7a0f2afc52a73", "2026-11-26", 436),
    "413": ("5e8a98ebb43947b764adbb5fd9cd48b376c2f8f8", "2026-11-26", 58),
    "627": ("0e46dd695a39d0de3dcd8357677f2683e813629b", "2026-11-27", 964),
    "856": ("9a92c7e829cd5720c50ac3ff7bd1d8548d9c138d", "2026-11-27", 1907),
}

# Statement reviews against the sources (separate agent, 2026-11-29).
REVIEWED = {
    "12": dict(
        divergences=(
            "None of substance. IsGood encodes 'no distinct a, b, c with a | b + c and b, c > a'; a is "
            "distinct from b and c because a < b and a < c. HasDensity 0 is natural density 0, matching "
            "the theorem of ErSa70 (p. 98), whose proof shows upper density 0. Working in ℕ is harmless: "
            "0 is inert, and 1 ∈ A forces A to be finite. If 'two larger terms' were read as allowing "
            "b = c, the formal statement would be slightly stronger than the paper."),
        notes=(
            "A separate AI agent checked the statement against the full text of ErSa70 (theorem on p. 98; "
            "eq. (11) uses distinct pairs) and erdosproblems.com/12, and checked in Lean that 0 ∈ A is inert "
            "and 1 ∈ A forces A finite. The proof halves the density by induction over nested arithmetic "
            "progressions, pairing residue classes j and 2n₀ − j modulo an element of A: more elementary "
            "than the paper's sieve argument, with no definitional loophole. No human review yet."),
        source_note="The Lean proof uses the same mechanism as eq. (11) of the paper, by a more elementary route."),
    "856": dict(
        divergences=(
            "None in substance. The definitions match Er70 and erdosproblems.com/856: k distinct elements "
            "with the same pairwise lcm, A ⊆ {1, …, N}, k ≥ 3. Er70 p. 127 literally states the weaker "
            "f_k(N) = o(log N); the bound ≪_k log N / log log N is what Erdős's displayed argument proves "
            "and is how erdosproblems.com and Formal Conjectures state it, so the formal statement is "
            "slightly stronger than Er70's literal text."),
        notes=(
            "A separate AI agent checked the statement against the scan of Er70 p. 127 and "
            "erdosproblems.com/856. The proof is Erdős's argument: t = a·p has fewer than k solutions, so "
            "(∑ 1/a)(∑_{p ≤ N} 1/p) ≤ (k − 1) H(N²), and log log N ≤ 2 ∑_{p ≤ N} 1/p via an Euler product, "
            "giving C = 6k. No degenerate case is used. No human review yet."),
        source_note="The Lean proof follows the argument Erdős gives on p. 127."),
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


for n, p in P.items():
    ns = f"Erdos{n}"
    pap = p["paper"]
    authors = "\n".join(f"      - {q(a)}" for a in pap["authors"])
    authors = f"    authors:\n{authors}\n" if pap["authors"] else ""
    rev = REVIEWED.get(n)
    note = ("The Lean proof was written by an AI prover from the formal statement alone. "
            + (rev["source_note"] if rev else "It has not been compared step by step with the source's argument.")
            + pap.get("note_extra", ""))
    oma_sha, oma_date, oma_pr = OMA[n]
    oma_url = f"https://github.com/lefttosolve2/open-math-agents/blob/{oma_sha}/proofs/{ns}.{p['decl']}.lean"
    divergences = rev["divergences"] if rev else (
        "None in the Lean statement relative to Formal Conjectures, which is copied verbatim. The "
        "statement has not yet been checked line by line against the cited source.")
    review_status = "agent-reviewed" if rev else "self-assessed"
    review_notes = ("Automated checks: the harness verifier, a kernel replay, a re-check from a fresh "
                    "clone, and this repository's build and Comparator run. "
                    + (rev["notes"] if rev else "The statement has not been reviewed against the source. No human review yet."))
    revision = ("The first call's proof failed to compile; the harness returned Lean's errors and the "
                "second call's revision was accepted." if p["calls"] == 2 else
                "The first call's proof was accepted.")
    text = f"""# yaml-language-server: $schema={SCHEMA}
version: "v0.4"

project:
  name: {q(p['name'])}
  description: {block(p['description'], 4)}
  authors:
    - "Jaaaayden"
  license: "Apache-2.0"
  responsible_maintainers:
    - "Jaaaayden"

classification:
  arxiv: [{', '.join(p['arxiv'])}]
  msc2020: [{', '.join(p['msc'])}]

sources:
  - title: {q(pap['title'])}
{authors}    type: {q(pap['type'])}
    location: {q(pap['location'])}
    relationship: independently-proves
    note: {block(note, 6)}
    author_endorsement: {pap['endorsement']}
  - title: "Erdős problem {n}"
    type: "web page"
    id: "https://www.erdosproblems.com/{n}"
    location: "https://www.erdosproblems.com/{n}"
    relationship: background
    contributors:
      - name: "Thomas Bloom"
        role: "editor of the Erdős Problems website"
    author_endorsement: n/a

related_formalizations:
  - id: "{FC}/FormalConjectures/ErdosProblems/{n}.lean"
    relationship: other
    note: {block(f"Formal Conjectures states {ns}.{p['decl']} with a sorry proof and marks it research solved with no formal proof. Challenge/Erdos{n}.lean copies that statement and its definitions verbatim, without the category attributes.", 6)}
  - id: "{oma_url}"
    relationship: independent
    note: {block(f"An earlier AI-produced proof of the same Formal Conjectures declaration, merged into lefttosolve2/open-math-agents on {oma_date} (PR #{oma_pr}). The proof here was found independently, by a model with no tool or web access, and does not use it.", 6)}

status:
  scope: {block(f"Complete proof of the single compared theorem {ns}.{p['decl']}, exactly as stated in Formal Conjectures. Other parts and variants of Erdős problem {n} are outside this submission.", 4)}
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
        wall_time: "{p['calls']} model call{'s' if p['calls'] > 1 else ''}, about {p['minutes']} minutes of model time"
        spend_usd: "subscription-based (about ${p['usd']:.2f} at API prices)"
        hardware: "local machine (Lean in WSL), model via subscription"
      prompting_notes: "Statement-only prompt; no informal proof or paper was supplied."
    - method: agent
      models: ["Claude Opus 5.5 (claude-opus-5-5)"]
      framework: "Claude Code"
      tool_setup: {block("Ported the accepted proof from the Formal Conjectures toolchain (Lean v4.33.1) to Lean v4.35.0-rc2 and its Mathlib, and packaged it in this repository.", 8)}
      prompting_notes: "The human asked for the verified proofs to be packaged for Palomar."
  spend_usd: "subscription-based"
  notes: {block("A human chose the problem set (Formal Conjectures statements marked research solved with no formal proof), ran the harness and requested this packaging. No human wrote proof code.", 4)}

fidelity:
  divergences: {block(divergences, 4)}

review:
  status: "{review_status}"
  reviewers:
    - "{'a separate Claude Opus 5.5 agent' if rev else 'none'}"
  notes: {block(review_notes, 4)}

alignment:
  namespace: {ns}
  statements:
    - source: {q(p['informal'])}
      lean: {ns}.{p['decl']}
      module: Solution.Erdos{n}
      status: proved
      note: "Statement and definitions as in Formal Conjectures; see Challenge/Erdos{n}.lean."

acknowledgements: {block("Formal Conjectures (statements and definitions, Apache-2.0); Mathlib; the Palomar template.", 2)}
"""
    path = OUT / "formalization" / f"erdos{n}.yaml"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text, encoding="utf-8", newline="\n")
    print("wrote", path)
