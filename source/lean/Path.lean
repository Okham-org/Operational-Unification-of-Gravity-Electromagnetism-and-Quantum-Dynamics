import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Linarith

/-!
Connected sets of zeros of the Riemann zeta function.
The path hypothesis is conditional. No existence of such paths is assumed globally.
-/

open Filter Set
open scoped Topology ComplexConjugate

namespace Okham

/-- A preconnected set of zeros of zeta has at most one element.
No strip assumption is needed. The identity theorem is used only away from 1. -/
theorem zeta_zero_preconnected_subsingleton {S : Set ℂ} (hS : IsPreconnected S)
    (hzero : ∀ z ∈ S, riemannZeta z = 0) : S.Subsingleton := by
  by_contra hn
  have hnt : S.Nontrivial := Set.not_subsingleton_iff.mp hn
  obtain ⟨z, hz, hz1⟩ : ∃ z ∈ S, z ≠ 1 := hnt.exists_ne 1
  have hfreq : ∃ᶠ w in 𝓝[≠] z, w ∈ S :=
    frequently_mem_iff_neBot.mpr (hS.preperfect_of_nontrivial hnt z hz)
  have hzeros : ∃ᶠ w in 𝓝[≠] z, riemannZeta w = 0 :=
    hfreq.mono (fun w hw => hzero w hw)
  have hconn : IsConnected ({1}ᶜ : Set ℂ) :=
    isConnected_compl_singleton_of_one_lt_rank (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) _
  have hid := analyticOn_riemannZeta.eqOn_zero_of_preconnected_of_frequently_eq_zero
    hconn.isPreconnected (show z ∈ ({1}ᶜ : Set ℂ) from hz1) hzeros
  have hbad : riemannZeta 0 = 0 := hid (show (0 : ℂ) ∈ ({1}ᶜ : Set ℂ) by simp)
  norm_num [riemannZeta_zero] at hbad

/-- If the entire path to the reflected point consists of zeros, it cannot move. -/
theorem critical_of_zeta_zero_path {s : ℂ} (γ : Path s (1 - conj s))
    (hzero : ∀ t, riemannZeta (γ t) = 0) : s.re = 1 / 2 := by
  have hsub : (Set.range γ).Subsingleton :=
    zeta_zero_preconnected_subsingleton (isPreconnected_range γ.continuous) (by
      rintro _ ⟨t, rfl⟩
      exact hzero t)
  have heq : s = 1 - conj s := hsub γ.source_mem_range γ.target_mem_range
  have hre := congrArg Complex.re heq
  simp only [Complex.sub_re, Complex.one_re, Complex.conj_re] at hre
  linarith

#print axioms zeta_zero_preconnected_subsingleton
#print axioms critical_of_zeta_zero_path

end Okham
