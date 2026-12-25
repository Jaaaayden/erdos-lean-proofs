#!/usr/bin/env python3
"""Print the comparator/*.json files of one CI shard, the largest proofs spread evenly.

Usage: scripts/comparator-shard.py <shard, from 0> --of <number of shards>

Every configuration is in exactly one shard, and an empty shard is an error: with no arguments
scripts/verify-comparator.sh would check everything.
"""
import argparse
import json
import pathlib

ROOT = pathlib.Path(__file__).resolve().parents[1]


def proof_size(config: pathlib.Path) -> int:
    module = json.loads(config.read_text(encoding="utf-8"))["solution_module"]
    return (ROOT / (module.replace("Solution.", "LeanResearchProofs.", 1).replace(".", "/") + ".lean")).stat().st_size


def shard(index: int, of: int) -> list[pathlib.Path]:
    configs = sorted((ROOT / "comparator").glob("*.json"), key=lambda c: (-proof_size(c), c.name))
    return configs[index::of]


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("shard", type=int)
    ap.add_argument("--of", type=int, required=True)
    a = ap.parse_args()
    if not 0 <= a.shard < a.of:
        ap.error("the shard must be from 0 to --of minus 1")
    mine = shard(a.shard, a.of)
    if not mine:
        ap.error("no configurations in this shard; use fewer shards")
    print(" ".join(c.relative_to(ROOT).as_posix() for c in mine))
