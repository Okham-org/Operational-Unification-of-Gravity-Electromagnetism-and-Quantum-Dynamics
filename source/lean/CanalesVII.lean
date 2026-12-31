import SensorVII
import BitVII

/-!
Mínimo exacto de canales reales continuos para un toro de dos fases.
El sensor es fijo a lo largo de los pasos. m cuenta las lecturas anteriores
que se conservan completas, además de la actual. Se exige distinguir
todos los estados iniciales. La dinámica es reversible.
-/
noncomputable section
namespace CanalesVII
open PlanoVII ToroVII SensorVII

def admite (q : Circle) (m d : ℕ) : Prop :=
  ∃ g : Fin d → Toro → ℝ, (∀ i, Continuous (g i)) ∧ ∀ p v : Toro,
    (∀ i k, k ≤ m → g i (paso q k p) = g i (paso q k v)) → p = v

open scoped Classical in
def minimo (q : Circle) (m : ℕ) : ℕ :=
  if m = 0 ∨ q = 1 then 3 else if m = 1 ∨ q^2 = 1 then 2 else 1

theorem ampliar {q : Circle} {m d n e : ℕ} (h : admite q m d)
    (ht : m ≤ n) (hd : d ≤ e) : admite q n e := by
  obtain ⟨g,hg,hf⟩ := h
  let f (i : Fin e) := if hi : i.val < d then g ⟨i.val,hi⟩ else fun _ => (0:ℝ)
  refine ⟨f,?_,?_⟩
  · intro i
    unfold f
    split
    · exact hg _
    · exact continuous_const
  · intro p v he
    apply hf
    intro i k hk
    simpa [f,i.isLt] using he (Fin.castLE hd i) k (hk.trans ht)

theorem tres_canales (q : Circle) (m : ℕ) : admite q m 3 := by
  let r : ℝ := 1/2
  let g : Fin 3 → Toro → ℝ :=
    ![fun p => (plano r p).re, fun p => (plano r p).im, altura r]
  obtain ⟨hf,hh,_⟩ := lecturas_continuas r
  refine ⟨g,?_,?_⟩
  · intro i
    fin_cases i
    · exact Complex.continuous_re.comp hf
    · exact Complex.continuous_im.comp hf
    · exact hh
  · intro p v he
    have h (i : Fin 3) : g i p = g i v := by
      simpa only [inicial] using he i 0 (Nat.zero_le _)
    exact tres_fiel (r:=r) (by norm_num [r]) (by norm_num [r])
      (Prod.ext (Complex.ext (h 0) (h 1)) (h 2))

theorem dos_canales (q : Circle) (m : ℕ) (hm : 1 ≤ m) (hq : q ≠ 1) :
    admite q m 2 := by
  let g : Fin 2 → Toro → ℝ := ![fun p => (par p).re, fun p => (par p).im]
  refine ⟨g,?_,?_⟩
  · intro i
    fin_cases i
    · exact Complex.continuous_re.comp (sensores 0).1
    · exact Complex.continuous_im.comp (sensores 0).1
  · intro p v he
    have h (k : ℕ) (hk : k ≤ m) : par (paso q k p) = par (paso q k v) :=
      Complex.ext (he 0 k hk) (he 1 k hk)
    exact dos q hq (Prod.ext (by simpa only [inicial] using h 0 (Nat.zero_le _)) (h 1 hm))

theorem un_canal (q : Circle) (m : ℕ) (hm : 2 ≤ m) (hq : q^2 ≠ 1) :
    admite q m 1 := by
  let r : ℝ := 1/2
  refine ⟨fun _ => uno r, fun _ => (sensores r).2,?_⟩
  intro p v he
  apply tres_muestras (r:=r) (by norm_num [r]) (by norm_num [r]) q (mt (sin_seno q).mp hq)
  exact Prod.ext (by simpa only [inicial] using he 0 0 (Nat.zero_le _))
    (Prod.ext (he 0 1 (by omega)) (he 0 2 hm))

theorem cero (q : Circle) (m : ℕ) : ¬ admite q m 0 := by
  rintro ⟨_,_,hi⟩
  exact imposible (fun _ => 0) continuous_const
    (fun p v _ => hi p v (fun i => Fin.elim0 i))

theorem sin_variacion (q : Circle) (m : ℕ) (h : m = 0 ∨ q = 1) :
    ¬ admite q m 2 := by
  rintro ⟨g,hg,hi⟩
  apply dos_reales (hg 0) (hg 1)
  intro p v he
  apply hi
  intro i k hk
  have e (x : Toro) : paso q k x = x := by
    rcases h with ht|ht
    · rw [show k = 0 by omega, inicial]
    · simp [paso,ht]
  rw [e,e]
  fin_cases i
  · exact (Prod.mk.inj he).1
  · exact (Prod.mk.inj he).2

theorem dos_posiciones (q : Circle) (m : ℕ) (h : m ≤ 1 ∨ q^2 = 1) :
    ¬ admite q m 1 := by
  rintro ⟨g,hg,hi⟩
  apply dos_reales (hg 0) ((hg 0).comp (paso_continuo q 1))
  intro p v he
  obtain ⟨h0,h1⟩ := Prod.mk.inj he
  apply hi
  intro i k hk
  have ha : q^k = 1 ∨ q^k = q := by
    rcases h with hm|hq
    · have : k ≤ 1 := hk.trans hm
      interval_cases k <;> simp
    · rw [pow_eq_pow_mod k hq]
      have hlt : k % 2 < 2 := Nat.mod_lt _ (by decide)
      interval_cases k % 2 <;> simp
  rw [Subsingleton.elim i (0 : Fin 1)]
  rcases ha with ha|ha
  · simpa [paso,ha] using h0
  · simpa [Function.comp_def,paso,ha] using h1

theorem alcanza (q : Circle) (m : ℕ) : admite q m (minimo q m) := by
  unfold minimo
  split
  · exact tres_canales q m
  · rename_i h
    push Not at h
    split
    · exact dos_canales q m (by omega) h.2
    · rename_i hh
      push Not at hh
      exact un_canal q m (by omega) hh.2

theorem cota {q : Circle} {m d : ℕ} (h : admite q m d) : minimo q m ≤ d := by
  unfold minimo
  split
  · rename_i hs
    by_contra! hlt
    exact sin_variacion q m hs (ampliar h le_rfl (by omega))
  · split
    · rename_i hs
      by_contra! hlt
      exact dos_posiciones q m (hs.imp_left (fun e => e.le)) (ampliar h le_rfl (by omega))
    · by_contra! hlt
      exact cero q m (ampliar h le_rfl (by omega))

theorem dimension (q : Circle) (m d : ℕ) : admite q m d ↔ minimo q m ≤ d :=
  ⟨cota, fun h => ampliar (alcanza q m) le_rfl h⟩

theorem reloj (m : ℕ) :
    minimo cuarto m = if m = 0 then 3 else if m = 1 then 2 else 1 := by
  have hh : cuarto^2 ≠ 1 := mt (sin_seno cuarto).mpr (by simp [giro])
  have h : cuarto ≠ 1 := by intro e; exact hh (by rw [e,one_pow])
  simp [minimo,hh,h]

end CanalesVII
end
