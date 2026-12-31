# Water mixtures and the sign of the vessel correction

[Chemistry 106, Experiment 1 – Hot & Cold](https://www.uwosh.edu/faculty_staff/gutow/Chem_106_F07/VG_Example_Calorimetry_Report.pdf), University of Wisconsin Oshkosh, Section 2, Group 3, 1 October 2007. Pages 3–6 describe the teaching apparatus. Tables 1 and 2, pp. 7–9, supply the calibration mixtures. Each row describes one vessel in one trial. The chemical reactions are excluded.

The input uses the hot reading just before cold water was added, after the initial decrease. The final readings in Table 1 are 35.2 and 28.1 °C. The prose on p. 6 gives 35.0 and 28.0 °C. We consistently use the tables. The authors discarded trial 1 after inspecting the inferred capacities and retained trial 2 despite a negative capacity in its second vessel because time was limited. We report the trials separately.

| Trial.vessel | Hot mass (g) | Cold mass (g) | Hot (°C) | Cold (°C) | Predicted (°C) | Recorded (°C) | Error (°C) | Required capacity (J/K) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1.1 discarded | 50.93 | 50.54 | 44.7 | 19.73 | 32.2630 | 35.2 | −2.9370 | +131.25 |
| 1.2 discarded | 65.05 | 83.28 | 42.1 | 19.73 | 29.5403 | 28.1 | +1.4403 | −63.85 |
| 2.1 retained | 24.80 | 28.27 | 38.0 | 20.0 | 28.4115 | 29.8 | −1.3885 | +37.60 |
| 2.2 retained | 32.35 | 23.43 | 36.6 | 20.2 | 29.7113 | 29.5 | +0.2113 | −6.95 |

Error is predicted minus recorded. The mean absolute errors are 0.7999 °C in trial 2 and 2.1887 °C in trial 1. Each summarizes only two readings. The displayed precision supports replication.

## What selects the split

Let $m_h,m_c$ denote the hot and cold masses and $T_h>T_c$ their temperatures before mixing. Work at constant pressure and measure excess enthalpy above the cold baseline, divided by the common constant specific heat, in g K. The prediction assumes thermal isolation, fixed masses, liquid water and negligible heat capacity of the vessel. Conservation alone gives

$$
e_h+e_c=D,\qquad D=m_h(T_h-T_c).
$$

Even under nonnegativity this permits $(D-s,s)$ for every $0\le s\le D$. The calculation supplies a common final temperature and linear calorimetric response,

$$
e_h=m_h(T-T_c),\qquad e_c=m_c(T-T_c).
$$

This selects $e_h:e_c=m_h:m_c$. The conventional balance $m_h(T_h-T)=m_c(T-T_c)$ yields $T_0=(m_hT_h+m_cT_c)/(m_h+m_c)$. Both calculations agree as exact fractions for all four mixtures. The stronger local subdivision assumptions in LocalPool.water also imply a common temperature under linear response. Identifying stabilized readings experimentally required following a time series. This model predicts neither mixing speed nor equilibration time.

## Diagnostic after prediction

All four predictions are fixed before consulting any recorded final temperature $T_*$. Now admit a vessel initially equilibrated with the hot water, as in the protocol. With no other transfers, the required effective capacity is

$$
C=c_p\left[m_c\frac{T_*-T_c}{T_h-T_*}-m_h\right]
 =c_p(m_h+m_c)\frac{T_*-T_0}{T_h-T_*},
\qquad c_p=4.184\ {\rm J/(g\,K)} .
$$

Since $T_c<T_*<T_h$, a passive vessel with $C\ge0$ requires $T_*\ge T_0$. Both readings from vessel 2 violate this condition. The model and observations therefore conflict under these assumptions. A heat leak, a different initial vessel temperature, incomplete mixing or reading error could affect the balance. The calculation cannot identify the cause. Positive inferred capacity indicates compatibility only.

Table 2 gives about 43 for vessel 1, with incomplete units. Using the rounded intermediate heats reproduces $(1200-850)/8.2=42.68$ J/K to two decimals. Direct calculation from the tabulated masses and temperatures gives 37.60 J/K.

For a rounding check vary each temperature by half the last reported digit and each net mass by ±0.01 g, allowing for two weighings to the nearest centigram. The required capacity increases with $m_c,T_*$ and decreases with $m_h,T_h,T_c$. The extreme corners give −10.19 to −3.61 J/K for row 2.2. The sign survives display rounding. This box excludes instrument bias and other experimental uncertainties.

Run the numerical checks from the [exchange directory](../../README.md). The twelve systems in systems.json record the free split, the determined equilibrium and the posterior diagnostic for each mixture. The script and its output retain Spanish labels.
