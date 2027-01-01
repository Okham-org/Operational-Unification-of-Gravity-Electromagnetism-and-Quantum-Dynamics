import Circuits

/-! Synchronous finite-state feedback from NAND circuits.
At every tick all gates see the same old register. All new bits are
latched together until the next tick. Retention and timing are explicit
assumptions of run, not consequences of the truth table. -/
namespace ArmCircuit.Feedback

abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Bank (n : ℕ) := Fin n → Circuit n
variable {n : ℕ}

def nextState (g : Bool → Bool → Bool) (bank : Bank n) (v : Bits n) : Bits n :=
  fun i => (bank i).eval g v

def run (g : Bool → Bool → Bool) (bank : Bank n) (v : Bits n) : ℕ → Bits n
  | 0 => v
  | t+1 => nextState g bank (run g bank v t)

/-- The same n circuits work for all states and all time horizons. -/
theorem universal (g : Bool → Bool → Bool) (hg : ∀ x y, g x y = !(x && y))
    (f : Bits n → Bits n) :
    ∃ bank : Bank n, ∀ v t, run g bank v t = f^[t] v := by
  have bits : ∀ i : Fin n, ∃ c : Circuit n, ∀ v, c.eval g v = f v i :=
    fun i => ArmCircuit.universal g hg (fun v => f v i)
  choose bank hbank using bits
  refine ⟨bank, fun v t => ?_⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run, ih, Function.iterate_succ_apply']
    exact funext fun i => hbank i _

/-- Feed the predicted next reading into the command port at the current
tick. The forecast assumes a known deterministic policy and the full state. -/
theorem forecast (g : Bool → Bool → Bool) (hg : ∀ x y, g x y = !(x && y))
    (f : Bits n → Bits n) (read : Bits n → Bool) (h : ℕ) :
    ∃ (bank : Bank n) (command : Circuit n),
      (∀ v t, run g bank v t = f^[t] v) ∧
      ∀ v t, command.eval g (run g bank v t) = read (run g bank v (t+h)) := by
  obtain ⟨bank,hb⟩ := universal g hg f
  obtain ⟨command,hc⟩ := ArmCircuit.universal g hg (fun v => read (f^[h] v))
  refine ⟨bank,command,hb,fun v t => ?_⟩
  rw [hc, hb, hb, Nat.add_comm t h, Function.iterate_add_apply]

/-- Can the present, possibly lossy, reading determine the following one? -/
theorem readout_obstruction {X Y : Type*} (f : X → X) (read : X → Y) {v w : X}
    (same : read v = read w) (different : read (f v) ≠ read (f w)) :
    ¬ ∃ d : Y → Y, ∀ s, d (read s) = read (f s) := by
  rintro ⟨d,h⟩
  apply different
  rw [← h, ← h, same]

/-- First bit is the command. Second bit stores the preceding command. -/
def policy (v : Bits 2) : Bits 2 := ![!(v 0 && v 1), v 0]

def controller : Bank 2 :=
  ![Circuit.gate (.input 0) (.input 1), Circuit.input 0]

theorem controller_step (g : Bool → Bool → Bool) (hg : ∀ x y, g x y = !(x && y))
    (v : Bits 2) (t : ℕ) :
    run g controller v (t+1) = policy (run g controller v t) := by
  rw [run]
  funext i
  fin_cases i <;> simp [nextState, controller, policy, Circuit.eval, hg]

theorem controller_cycle :
    policy ![true,false] = ![true,true] ∧
    policy ![true,true] = ![false,true] ∧
    policy ![false,true] = ![true,false] := by
  decide

theorem command_alone_insufficient :
    ¬ ∃ d : Bool → Bool, ∀ s : Bits 2, d (s 0) = policy s 0 := by
  exact readout_obstruction policy (fun s => s 0)
    (v := ![true,false]) (w := ![true,true]) rfl (by decide)

#print axioms universal
#print axioms forecast
#print axioms readout_obstruction
#print axioms controller_step
#print axioms controller_cycle
#print axioms command_alone_insufficient

end ArmCircuit.Feedback
