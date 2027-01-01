import Discovery

/-! No amount of passive observation along this orbit distinguishes the two laws.
The second example has two linear exchanges sharing a conserved quantity but
with different equilibria at every nonzero total. -/
noncomputable section
namespace ExchangeDiscovery.Examples
open ExchangeDiscovery

def first (v : V) : V := (3*v.1/4 + v.2/8, v.1/2 + 3*v.2/4)
def total (v : V) := 2*v.1+v.2
def twin (v : V) : V := first v + ((total v - 8)^2/64, 0)

theorem preserves (x : V) : total (first x) = total x := by
  simp only [total, first]
  ring

theorem blind (n : ℕ) :
    twin^[n] (4,0) = first^[n] (4,0) ∧ total (first^[n] (4,0)) = 8 := by
  induction n with
  | zero => norm_num [total]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1]
    constructor
    · simp [twin, ih.2]
    · rw [preserves, ih.2]

theorem test_start :
    first (0,4) = (1/2,3) ∧ twin (0,4) = (3/4,3) ∧ total (twin (0,4)) ≠ total (0,4) := by
  norm_num [first, twin, total, Prod.ext_iff]

def share (s : ℝ) (x : V) : V := (s*(x.1+x.2), (1-s)*(x.1+x.2))

theorem common_total (s : ℝ) (x : V) : (share s x).1 + (share s x).2 = x.1+x.2 := by
  simp only [share]
  ring

theorem no_common_rest {s t : ℝ} (ne : s ≠ t) (x : V)
    (hs : share s x = x) (ht : share t x = x) : x = 0 := by
  have eq : s*(x.1+x.2) = t*(x.1+x.2) := congrArg Prod.fst (hs.trans ht.symm)
  have zero := (mul_eq_zero.mp (show (s-t)*(x.1+x.2) = 0 by rw [sub_mul, eq, sub_self])).resolve_left
    (sub_ne_zero.mpr ne)
  calc
    x = share s x := hs.symm
    _ = 0 := by simp [share, zero]

#print axioms preserves
#print axioms blind
#print axioms test_start
#print axioms common_total
#print axioms no_common_rest
end ExchangeDiscovery.Examples
