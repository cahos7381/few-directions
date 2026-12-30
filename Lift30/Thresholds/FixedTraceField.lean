/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.FixedExtend
public import Lift30.Thresholds.FixedRational
/-!
# Which orders are available over one real cyclotomic field?
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {v : ℂ}

theorem four_admissible (K : IntermediateField ℚ ℝ) : Admissible K 4 :=
  ⟨le_rfl,Complex.I,Complex.isPrimitiveRoot_I,0,K.zero_mem,by simp [Complex.inv_I]⟩

theorem admissible_dvd (ha : Admissible K t) (hs : 4≤s) (hd : s∣t) : Admissible K s := by
  have ht : 0<t := by have := ha.1;omega
  have hw := Complex.isPrimitiveRoot_exp s (by omega)
  obtain ⟨_,_,_,h⟩ := ha.axes
  refine ⟨hs,_,hw,_,K.mul_mem (by norm_num : (2:ℝ)∈K)
    (h _ ((mem_roots ht).mpr ((hw.pow_eq_one_iff_dvd t).mpr hd))).1,?_⟩
  rw [Complex.inv_eq_conj (roots_unit (by omega : 0<s)
    ((mem_roots (by omega)).mpr hw.pow_eq_one)),Complex.add_conj]

theorem common_axis (ha : Admissible K t) (hb : Admissible K s)
    (hw : IsPrimitiveRoot w t) (hv : IsPrimitiveRoot v s) (hg : 2<t.gcd s) :
    Axes K w.im v := by
  have ht : 0<t := by have := ha.1;omega
  have hs : 0<s := by have := hb.1;omega
  have hx := Complex.isPrimitiveRoot_exp (t.gcd s) (by omega)
  obtain ⟨_,a,ha',he⟩ := roots_axes ha hw
    ((mem_roots ht).mpr ((hx.pow_eq_one_iff_dvd t).mpr (Nat.gcd_dvd_left ..)))
  obtain ⟨_,b,hb',hf⟩ := roots_axes hb hv
    ((mem_roots hs).mpr ((hx.pow_eq_one_iff_dvd s).mpr (Nat.gcd_dvd_right ..)))
  have h₁ : b≠0 := by
    intro h
    rw [h,zero_mul] at hf
    exact primitive_im hg hx hf
  refine ⟨(axes_primitive hb hv).1,a/b,K.div_mem ha' hb',?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff h₁,mul_comm v.im,←hf,he]

theorem cyclo_shared (ht : 6≤t) (he : Even t) (hw : IsPrimitiveRoot w t)
    (ha : Admissible (realCyclo w) s) (hg : 2<t.gcd s) : s∣t := by
  have ht' : 0<t := by omega
  have hb : Admissible (realCyclo w) t := ⟨by omega,w,hw,trace_mem ht' hw⟩
  have ha' := ha
  obtain ⟨hs,v,hv,_⟩ := ha
  obtain ⟨a,ha,b,hb',heq⟩ := axes_span (axes_primitive hb hw).1 (common_axis hb ha' hw hv hg)
  have hinc := trace_le_cyclo ht' hw
  have hv' : v∈cyclo w := by
    rw [heq]
    exact (cyclo w).add_mem (hinc ha) ((cyclo w).mul_mem (hinc hb') (mem_cyclo w))
  exact hv.dvd_of_pow_eq_one _ (cyclo_torsion ht' he hw hv' (by omega : 0<s) hv.pow_eq_one)

open Polynomial in
theorem joint_degree (ht : 0<t) (hw : IsPrimitiveRoot w t)
    (ha : Admissible (realCyclo w) s) : (t.lcm s).totient ∣ 2*t.totient := by
  obtain ⟨hs,v,hv,r,hr,he⟩ := ha
  have hs' : 0<s := by omega
  let L := cyclo w
  let : FiniteDimensional ℚ L :=
    IntermediateField.adjoin.finiteDimensional ((hw.isIntegral ht).tower_top)
  have hdim : Module.finrank ℚ L = t.totient := by
    rw [←natDegree_cyclotomic t ℚ,cyclotomic_eq_minpoly_rat hw ht]
    exact IntermediateField.adjoin.finrank ((hw.isIntegral ht).tower_top)
  let u : L := ⟨r,trace_le_cyclo ht hw hr⟩
  have hu : algebraMap L ℂ u = v+v⁻¹ := he
  let p : L[X] := C 1 * X^2 + C (-u) * X + C 1
  have hp : p.natDegree=2 := natDegree_quadratic one_ne_zero
  have hne : p≠0 := fun e => by rw [e,natDegree_zero] at hp;contradiction
  have hroot : aeval v p = 0 := by
    simp only [p,map_add,map_mul,map_pow,aeval_C,aeval_X,map_one,map_neg,hu]
    have hv0 := hv.ne_zero hs'.ne'
    field_simp
    ring
  have hdeg : (minpoly L v).natDegree ≤ 2 :=
    (natDegree_le_of_dvd (minpoly.dvd L v hroot) hne).trans_eq hp
  have hi : IsIntegral L v := (hv.isIntegral hs').tower_top
  have hpos := minpoly.natDegree_pos hi
  have h2 : (minpoly L v).natDegree ∣ 2 := by
    have : (minpoly L v).natDegree = 1 ∨ (minpoly L v).natDegree = 2 := by omega
    rcases this with e|e <;> simp [e]
  let M := IntermediateField.adjoin L ({v}:Set ℂ)
  let x : M := algebraMap L M (⟨w,mem_cyclo w⟩ : L)
  let y : M := ⟨v,IntermediateField.mem_adjoin_simple_self L v⟩
  have hx : IsPrimitiveRoot x t :=
    IsPrimitiveRoot.of_map_of_injective (f:=M.val) hw M.val.injective
  have hy : IsPrimitiveRoot y s :=
    IsPrimitiveRoot.of_map_of_injective (f:=M.val) hv M.val.injective
  have hxy := hx.pow_mul_pow_lcm hy ht.ne' hs'.ne'
  have ht' := Nat.lcm_pos ht hs'
  have hl : (t.lcm s).totient ∣ Module.finrank ℚ M := by
    rw [←natDegree_cyclotomic _ ℚ,cyclotomic_eq_minpoly_rat hxy ht']
    exact minpoly.degree_dvd (hxy.isIntegral ht').tower_top
  rw [←Module.finrank_mul_finrank ℚ L M, IntermediateField.adjoin.finrank hi,hdim] at hl
  rw [mul_comm 2]
  exact hl.trans (mul_dvd_mul_left _ h2)

theorem totient_lcm_low (ht : 0<t) (hg : t.gcd s≤2) :
    (t.lcm s).totient=t.totient*s.totient := by
  have h := Nat.totient_gcd_mul_totient_mul t s
  rw [←Nat.gcd_mul_lcm t s] at h
  have hp := Nat.gcd_pos_of_pos_left s ht
  have hd := dvd_trans (Nat.gcd_dvd_left t s) (Nat.dvd_lcm_left t s)
  rcases (show t.gcd s=1 ∨ t.gcd s=2 by omega) with e|e
  · simpa [e] using h
  rw [e] at h hd
  rw [Nat.totient_two,Nat.totient_mul_of_dvd hd] at h
  omega

theorem trace_orders (ht : 6≤t) (he : Even t) (hw : IsPrimitiveRoot w t) :
    Admissible (realCyclo w) s ↔ s=4 ∨ s=6 ∨ (4≤s ∧ s∣t) := by
  have ht' : 0<t := by omega
  have hb : Admissible (realCyclo w) t := ⟨by omega,w,hw,trace_mem ht' hw⟩
  constructor
  · intro ha
    by_cases hg : 2<t.gcd s
    · exact .inr (.inr ⟨ha.1,cyclo_shared ht he hw ha hg⟩)
    have hc := joint_degree ht' hw ha
    rw [totient_lcm_low ht' (by omega),mul_comm 2] at hc
    have hd := (mul_dvd_mul_iff_left (Nat.totient_pos.mpr ht').ne').mp hc
    have h₁ : Eligible 1 s := ⟨ha.1,by simpa using Nat.le_of_dvd (by decide) hd⟩
    exact h₁.one.imp_right Or.inl
  rintro (rfl|rfl|⟨hs,hd⟩)
  · exact four_admissible _
  · exact six_admissible _
  exact admissible_dvd hb hs hd

theorem largest_trace (ht : 6≤t) (he : Even t) (hw : IsPrimitiveRoot w t) :
    Largest (realCyclo w) t := by
  refine ⟨⟨by omega,w,hw,trace_mem (by omega) hw⟩,?_⟩
  intro s hs
  rcases (trace_orders ht he hw).mp hs with rfl|rfl|⟨_,hd⟩
  · omega
  · omega
  exact Nat.le_of_dvd (by omega) hd

end Directions.BandGap.Lift.Drop
