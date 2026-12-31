# Joint field and clock test

[JointProtocol.lean](JointProtocol.lean) connects an expanding twelve-sector field model and two stationary Schwarzschild observations. For a trial satisfying the stated preparation and calibration hypotheses, `Trial.identification` proves that a dimensionless comparison passes exactly when one positive Newton coupling satisfies both physical constraints. `Trial.end_to_end` relates the four estimates. `Trial.withheld_scan` predicts the second spacing using the first scan and independently supplied transfer and field data.

[FieldBridge.lean](FieldBridge.lean) specifies the source and energy assumptions. [GainTest.lean](GainTest.lean) explains how common calibration errors can preserve agreement and bias the inferred coupling. [ShortScan.lean](ShortScan.lean) states the phase bound needed for the shorter measurement. The theorems are conditional. Existence of a physical preparation, independent calibration and experimental agreement remain open.

## Reproduce the checks

From the directory containing `joint/`, run the numerical checks with Python 3.12 or later and its standard library.

```sh
python3 -B joint/verify.py --numeric-only
```

The five programs use published torsion and clock data for separate comparisons and synthetic records for the joint test. In [protocol_checks.py](protocol_checks.py), `forecast` takes the first spacing in clock periods. Only `compare` takes the second. The example predicts approximately 8.2492 periods. The deliberately biased records test sensitivity. Numerical tolerances do not describe an experimental uncertainty.

For the proofs, use Lean 4.38.0-rc2 with Mathlib revision `3b556f815b813d7d43e156c4ffc2c07abb413ce0` and its dependencies already built. With the matching Lean executable on PATH and compiled libraries on LEAN_PATH, run

```sh
python3 -B joint/verify.py --lean-only
```

Alternatively, set `proofs` below in the extracted directory, then run the second line from a configured Lake project with the matching libraries already available.

```sh
proofs="$(pwd)/joint/verify.py"
lake env python3 -B "$proofs" --lean-only
```

Omit the option for both checks. The verifier works offline, compiles in a fresh temporary directory, treats warnings as errors, checks joint imports and audits 147 declarations in the 16 study modules. It permits only `propext`, `Classical.choice` and `Quot.sound` as axiom dependencies.

The full supplement provides 48 prerequisite modules under `normalization/` and `measures/`. The compact edition carries the same files in `joint/prior/`. The command `python3 -B joint/verify.py --dependencies` prints source and compact paths as two tab-separated columns.

