import Selector

/-! Executable rational examples. The sensor is simulated for positive integral
real exponents. These are regression tests, not proofs of the simulator. -/
namespace ArmPlan

def realHeight (p n b : ℕ) : ℚ :=
  let g : ℕ := 2^b
  let d := n^p
  (((2*g + d) / (2*d) : ℕ) : ℚ) / g

def realGate (sense : ℕ → ℕ → ℚ) (ε : ℚ) (plan : Choice) : Bool :=
  let b := plan.2
  let m := count plan.1
  let q := (1:ℚ) / 2^b
  let h := sense 2 b
  let H := h + q/2
  let v := 1 - 2*h
  let margin := |v| - 2*q
  if 1 ≤ H ∨ margin ≤ 0 then false else
  let l := sense (m-1) b + q/2
  let t := (1 + (q/2)/(1-H)) * l / 2
  let total := t + m*q
  if ε * margin < total then false else
  let y := (List.range m).foldl (fun acc i =>
      if i%2 = 0 then acc + sense (i+1) b else acc - sense (i+1) b) (0:ℚ)
  decide (total + 2*q * |y/v| ≤ ε * margin)

def runReal (p target k b : ℕ) : Option (ℕ × ℕ) :=
  (selectGrid (realGate (realHeight p) (1/(target:ℚ))) k b).map
    (fun plan => (count plan.1, plan.2))

#guard runReal 2 100 6 20 == some (16,13)
#guard runReal 2 10000 7 28 == some (128,23)
#guard runReal 3 10000 6 24 == some (32,20)
#guard runReal 4 10000 5 24 == some (16,18)
#guard runReal 2 200 6 15 == some (32,15)
#guard runReal 2 200 6 24 == some (16,17)
#guard runReal 1 100 6 24 == none
#guard runReal 2 10000 7 12 == none

end ArmPlan
