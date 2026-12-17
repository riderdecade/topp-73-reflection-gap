"""Build and audit the reflection-gap proofs using Python's standard library."""
import argparse
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def lake(*args):
    print("+ lake", *args, flush=True)
    subprocess.run(["lake", *args], check=True, cwd=ROOT)


def check_sources():
    # A quick text check, separate from the kernel and transitive axiom checks.
    forbidden = re.compile(
        r"\b(?:sorry|admit|axiom|native_decide|implemented_by|ofReduceBool|ofReduceNat)\b"
        r"|@\[\s*extern\b|\bset_option\s+debug\."
    )
    sources = [ROOT / "ReflectionGap.lean"]
    for directory in ("ReflectionGap", "third_party"):
        sources.extend(sorted((ROOT / directory).rglob("*.lean")))
    for source in sources:
        text = source.read_text(encoding="utf-8")
        code = re.sub(r"/-.*?-/|--[^\n]*", "", text, flags=re.DOTALL)
        match = forbidden.search(code)
        if match:
            raise SystemExit(f"{source.relative_to(ROOT)} contains {match.group(0)!r}")
    print(f"Scanned {len(sources)} Lean sources", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", action="store_true", help="fetch Mathlib build artifacts first")
    args = parser.parse_args()
    check_sources()
    if args.cache:
        lake("exe", "cache", "get")
    lake("build")
    for script in ("CheckTheorems.lean", "KernelReplay.lean"):
        lake("env", "lean", f"scripts/{script}")
    print("VERIFICATION PASSED")


if __name__ == "__main__":
    main()
