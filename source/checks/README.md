# Reading the comparison data

To reproduce the finite and arithmetic checks, run the following command from the source directory using Python and NumPy with assertions enabled.

```sh
python3 -B examples/comparisons.py
```

The [script](../examples/comparisons.py) independently enumerates the five partitions of each of the 5,832 three-state systems in Appendix C.1. It tests stability by examining every candidate refinement. It then verifies the verdict on the original partition by searching pairs of states directly. Of 29,160 comparisons, 9,990 retain all required distinctions and 19,170 admit a counterexample.

The script also checks both energy scales, radial heat transfer, 13,200 midpoint steps, 1,089 ordered pairs of rates, four retrospective prediction errors and the mathematical controls of Sections 20.1–20.3. See [the reference output](comparisons.txt).

[The 19 trajectory summaries](p14.txt) are historical aggregates. The script verifies their reported sample counts, peak balance error and selected controls. It cannot regenerate the 313,219 underlying states or validate their individual residuals from these summaries. The [historical Lean log](verification.txt) describes a separate verification of the base mathematical library.
