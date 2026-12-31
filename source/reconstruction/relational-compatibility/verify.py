"""Check this batch in an extracted source tree using the shared public verifier."""
import argparse
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parents[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--records-only", action="store_true", help="Skip Lean compilation and replay")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run Python without optimization")
    subprocess.run(["sha256sum", "--quiet", "-c", "SHA256SUMS"], cwd=HERE, check=True)
    spec = spec_from_file_location("reconstruction_checks", HERE.parent / "verify.py")
    checks = module_from_spec(spec)
    spec.loader.exec_module(checks)
    batch = json.loads(checks.read(HERE / "batch.json"))
    for name, checksum in batch["base_sha256"].items():
        checks.require(checks.digest(SOURCE / name) == checksum, "Check " + name)
    names = checks.declarations(HERE, batch)
    print(f"PASS {HERE.name} input checksums and {len(names)} indexed declarations", flush=True)
    data = subprocess.check_output([sys.executable, "-B", "experiment.py"], cwd=HERE, text=True)
    checks.require(json.loads(data) == json.loads(checks.read(HERE / "synthetic.json")),
                   "Synthetic comparison failed")
    print("PASS synthetic comparison for three preparations and six windows each", flush=True)
    if args.records_only:
        print("Lean replay skipped.")
        return
    checks.check_environment()
    checks.builder.replay((HERE.name, batch, names))


if __name__ == "__main__":
    main()
