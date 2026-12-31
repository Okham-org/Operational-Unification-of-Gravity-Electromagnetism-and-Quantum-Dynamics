import Mathlib.Data.Int.Basic

/- Independent statements of 16 degree identities. Letters denote
integer weights, local to each check. They are not positive physical values.
The real-valued results are in the other modules. -/
namespace Degrees

theorem flux_1 (d h l : ℤ) : (((d + d) - h) - (l + l)) = ((d + d) - ((l + l) + h)) := by omega
theorem flux_2 (d h l : ℤ) : (((l + l) + h) - (d + d)) = ((l + l) + (h - (d + d))) := by omega
theorem flux_3 (d h l : ℤ) : (((l + l) + h) - (d + d)) = (((l + l) - (d + d)) + h) := by omega
theorem flux_4 (d h l : ℤ) : (((l + l) + h) - (d + d)) = ((l + l) - ((d + d) - h)) := by omega
theorem orbit_5 (i p x : ℤ) : ((x - i) + (i + p)) = (((x + p) + i) - i) := by omega
theorem orbit_6 (i p x : ℤ) : ((x - i) + (i + p)) = ((x + p) + (i - i)) := by omega
theorem orbit_7 (c i w : ℤ) : ((c + i) - (w + i)) = ((c - w) + (i - i)) := by omega
theorem orbit_8 (i p x : ℤ) : (x - (i + p)) = ((x - i) - p) := by omega
theorem orbit_9 (c i w : ℤ) : ((c - w) + i) = ((c + i) - w) := by omega
theorem orbit_10 (i p : ℤ) : ((i + p) - (i + p)) = ((i - i) + (p - p)) := by omega
theorem orbit_11 (i p : ℤ) : ((p + i) - (i + p)) = ((p - p) + (i - i)) := by omega
theorem orbit_12 (i p x : ℤ) : ((x - (i + p)) + p) = ((x + p) - (i + p)) := by omega
theorem static_13 (a f h : ℤ) : ((a - f) - (h + f)) = ((a - h) - (f + f)) := by omega
theorem static_14 (a f h : ℤ) : (((a - f) - h) - f) = ((a - h) - (f + f)) := by omega
theorem static_15 (a f h : ℤ) : (((a - f) - h) - f) = ((a - f) - (h + f)) := by omega
theorem torsion_16 (m p t : ℤ) : ((p - m) - (t + t)) = (((p - t) - t) - m) := by omega

end Degrees
