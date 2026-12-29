import Directions.FieldDegree

/-! Paper II. The reversal between two quadratic coordinate fields, Corollary 8.4. -/

noncomputable section
open Directions Directions.Arithmetic
open scoped Real

namespace FieldComparison

variable {K : IntermediateField ℚ ℝ} {a b : ℝ}

def Outside (x : ℝ) : Prop := ∀ r : ℚ, (r:ℝ) ≠ x

theorem outside {x : ℝ} {n k : ℕ} (hs : x^2 = n) (h : k*k < n) (h' : n < (k+1)*(k+1)) :
    Outside x := by
  rintro r rfl
  have he : IsSquare (n:ℚ) := ⟨r, by exact_mod_cast (show (n:ℝ) = r*r by nlinarith)⟩
  obtain ⟨u,hu⟩ := Rat.isSquare_natCast_iff.mp he
  rcases le_or_gt u k with ht | ht
  · exact h.not_ge (hu.trans_le (Nat.mul_le_mul ht ht))
  exact h'.not_ge ((Nat.mul_le_mul ht ht).trans_eq hu.symm)

theorem span_pair (hd : Module.finrank ℚ K = 2) (ha : a ∈ K) (ho : Outside a)
    (hb : b ∈ K) : ∃ r s : ℚ, (r:ℝ)*a + s = b := by
  let v : Fin 2 → K := ![⟨a,ha⟩, 1]
  have hi : LinearIndependent ℚ v := by
    rw [linearIndependent_fin2]
    refine ⟨one_ne_zero, ?_⟩
    intro c he
    apply ho c
    have hx : c • (1:K) = ⟨a,ha⟩ := he
    simpa [Algebra.smul_def] using congrArg K.val hx
  have ht := hi.span_eq_top_of_card_eq_finrank (by simp [hd])
  have hm : (⟨b,hb⟩:K) ∈ Submodule.span ℚ (Set.range v) := by rw [ht];trivial
  have hv : Set.range v = {(⟨a,ha⟩:K),1} := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [v]
    rintro (rfl | (hx : x = 1))
    · exact ⟨0,rfl⟩
    exact ⟨1,hx.symm⟩
  rw [hv] at hm
  obtain ⟨r,s,he⟩ := Submodule.mem_span_pair.mp hm
  refine ⟨r,s,?_⟩
  simpa [v, Algebra.smul_def] using congrArg K.val he

theorem exclude {m n : ℕ} (hd : Module.finrank ℚ K = 2) (ha : a ∈ K)
    (h₁ : a^2 = m) (h₂ : b^2 = n) (hu : Outside a) (hv : Outside b)
    (hw : Outside (a*b)) : b ∉ K := by
  intro hb
  obtain ⟨r,s,he⟩ := span_pair hd ha hu hb
  have hr : (r:ℝ) ≠ 0 := by
    intro hh
    apply hv s
    simpa [hh] using he
  have hs : (s:ℝ) ≠ 0 := by
    intro hh
    apply hw (r*m)
    push_cast
    rw [←he,hh,←h₁]
    ring
  apply hu ((n-r^2*m-s^2)/(2*r*s))
  push_cast
  rw [div_eq_iff (by positivity : (2:ℝ)*r*s≠0),←h₁,←h₂,←he]
  ring

theorem sqrt_mem {t : ℝ} {n : ℕ} (ht : t ∈ K) (hs : (t:ℂ)^2 = n) :
    √(n:ℝ) ∈ K := by
  have he : t^2 = (n:ℝ) := by exact_mod_cast hs
  rw [← he,Real.sqrt_sq_eq_abs]
  exact (abs_choice t).elim (fun h => h.symm ▸ ht) (fun h => h.symm ▸ K.neg_mem ht)

theorem from_eight (ha : Admissible K 8) : √(2:ℝ) ∈ K := by
  obtain ⟨_,w,hw,t,ht,he⟩ := ha
  have hn := hw.ne_zero (by decide)
  have hp := hw.pow_ne_one_of_pos_of_lt (by decide : (4:ℕ)≠0) (by decide)
  have hc : (w^4-1)*(w^4+1)=0 := by linear_combination hw.pow_eq_one
  have hu := (mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr hp)
  suffices √((2:ℕ):ℝ) ∈ K by simpa using this
  refine sqrt_mem ht ?_
  rw [he]
  norm_num
  field_simp
  linear_combination hu

theorem from_twelve (ha : Admissible K 12) : √(3:ℝ) ∈ K := by
  obtain ⟨_,w,hw,t,ht,he⟩ := ha
  have hn := hw.ne_zero (by decide)
  have hp := hw.pow_ne_one_of_pos_of_lt (by decide : (6:ℕ)≠0) (by decide)
  have hc : (w^6-1)*(w^6+1)=0 := by linear_combination hw.pow_eq_one
  have hu := (mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr hp)
  have hf : (w^2+1)*(w^4-w^2+1)=0 := by linear_combination hu
  have ht' : w^2+1≠0 := by
    intro h
    apply hw.pow_ne_one_of_pos_of_lt (by decide : (4:ℕ)≠0) (by decide)
    linear_combination (w^2-1)*h
  have hx := (mul_eq_zero.mp hf).resolve_left ht'
  suffices √((3:ℕ):ℝ) ∈ K by simpa using this
  refine sqrt_mem ht ?_
  rw [he]
  norm_num
  field_simp
  linear_combination hx

theorem from_five (ha : Admissible K 5) : √(5:ℝ) ∈ K := by
  obtain ⟨_,w,hw,t,ht,he⟩ := ha
  have hn := hw.ne_zero (by decide)
  have hp := hw.ne_one (by decide)
  have hc : (w-1)*(w^4+w^3+w^2+w+1)=0 := by linear_combination hw.pow_eq_one
  have hu := (mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr hp)
  suffices √((5:ℕ):ℝ) ∈ K by simpa using this
  refine sqrt_mem (K.add_mem (K.add_mem ht ht) K.one_mem) ?_
  push_cast
  rw [he]
  field_simp
  linear_combination 4*hu

theorem from_ten (ha : Admissible K 10) : √(5:ℝ) ∈ K := by
  obtain ⟨_,w,hw,t,ht,he⟩ := ha
  have hn := hw.ne_zero (by decide)
  apply from_five
  refine ⟨by decide,w^2,hw.pow_of_dvd (by decide : (2:ℕ)≠0) (by decide),
    t^2-2, K.sub_mem (K.pow_mem ht 2) (by norm_num),?_⟩
  push_cast
  rw [he]
  field_simp
  ring

theorem field_eq (hd : Module.finrank ℚ K = 2) (ha : a ∈ K) (ho : Outside a) :
    K = IntermediateField.adjoin ℚ ({a} : Set ℝ) := by
  refine le_antisymm ?_ (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr ha))
  intro b hb
  obtain ⟨r,s,he⟩ := span_pair hd ha ho hb
  let L := IntermediateField.adjoin ℚ ({a} : Set ℝ)
  rw [← he]
  exact L.add_mem (L.mul_mem (by simp) (IntermediateField.mem_adjoin_simple_self ℚ a))
    (by simp)

theorem order_list [FiniteDimensional ℚ K] {h : ℕ} (hd : Module.finrank ℚ K = 2)
    (ha : Admissible K h) :
    h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 8 ∨ h = 10 ∨ h = 12 := by
  have hb := ha.bound
  rw [hd, show capacity 2 = 12 by decide] at hb
  obtain ⟨hh, w, hw, ht⟩ := ha
  have ht' := degree_dvd K (by omega) hw ht
  rw [hd] at ht'
  revert ht'
  interval_cases h <;> decide

theorem four (K : IntermediateField ℚ ℝ) : Admissible K 4 := by
  refine ⟨by decide, Complex.I, Complex.isPrimitiveRoot_I, 0, K.zero_mem, ?_⟩
  simp [Complex.inv_I]

theorem root_outside {d k : ℕ} (h : k*k < d) (h' : d < (k+1)*(k+1)) :
    Outside (√(d:ℝ)) := outside (Real.sq_sqrt (by positivity)) h h'

theorem incompatible {d e k l t : ℕ} (hd : Module.finrank ℚ K = 2)
    (ha : √(d:ℝ) ∈ K) (h₁ : k*k < d) (h₂ : d < (k+1)*(k+1))
    (h₃ : l*l < e) (h₄ : e < (l+1)*(l+1)) (h₅ : t*t < d*e) (h₆ : d*e < (t+1)*(t+1)) :
    √(e:ℝ) ∉ K := by
  refine exclude (m:=d) (n:=e) hd ha (Real.sq_sqrt (by positivity)) (Real.sq_sqrt (by positivity))
    (root_outside h₁ h₂) (root_outside h₃ h₄) (outside ?_ h₅ h₆)
  rw [mul_pow,Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),Nat.cast_mul]

abbrev quad (d : ℕ) := IntermediateField.adjoin ℚ ({√(d:ℝ)} : Set ℝ)

/-- The only admissible orders are 4, 6 and h. -/
def Orders (K : IntermediateField ℚ ℝ) (h : ℕ) :=
  ∀ m : ℕ, Admissible K m ↔ m = 4 ∨ m = 6 ∨ m = h

theorem list_of_trace [FiniteDimensional ℚ K] {h : ℕ}
    (hd : Module.finrank ℚ K = 2) (hh : Admissible K h) (h₅ : √(5:ℝ) ∉ K)
    (h₈ : √(2:ℝ) ∈ K → 8 = h) (h₁₂ : √(3:ℝ) ∈ K → 12 = h) : Orders K h := by
  intro m
  constructor
  · intro hm
    rcases order_list hd hm with rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact (h₅ (from_five hm)).elim
    · exact .inr (.inl rfl)
    · exact .inr (.inr (h₈ (from_eight hm)))
    · exact (h₅ (from_ten hm)).elim
    · exact .inr (.inr (h₁₂ (from_twelve hm)))
  rintro (rfl | rfl | rfl)
  · exact four K
  · exact six_admissible K
  exact hh

theorem orders_eight : ∃ _ : FiniteDimensional ℚ (quad 2),
    Module.finrank ℚ (quad 2) = 2 ∧ Orders (quad 2) 8 := by
  obtain ⟨K, hK, ha, he⟩ := least_trace_field (by decide : 4 ≤ 8)
  rw [show Nat.totient 8 = 4 by decide] at he
  have hd : Module.finrank ℚ K = 2 := by omega
  have hm : √((2:ℕ):ℝ) ∈ K := by simpa using from_eight ha
  have ho := root_outside (by decide : 1*1 < 2) (by decide)
  have hk : K = quad 2 := field_eq hd hm ho
  rw [← hk]
  have h₅ : √(5:ℝ) ∉ K := by
    simpa using incompatible (e:=5) (k:=1) (l:=2) (t:=3) hd hm
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hn : √(3:ℝ) ∉ K := by
    simpa using incompatible (e:=3) (k:=1) (l:=1) (t:=2) hd hm
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨hK, hd, list_of_trace hd ha h₅ (fun _ => rfl) (fun h => (hn h).elim)⟩

theorem orders_twelve : ∃ _ : FiniteDimensional ℚ (quad 3),
    Module.finrank ℚ (quad 3) = 2 ∧ Orders (quad 3) 12 := by
  obtain ⟨K, hK, ha, he⟩ := least_trace_field (by decide : 4 ≤ 12)
  rw [show Nat.totient 12 = 4 by decide] at he
  have hd : Module.finrank ℚ K = 2 := by omega
  have hm : √((3:ℕ):ℝ) ∈ K := by simpa using from_twelve ha
  have ho := root_outside (by decide : 1*1 < 3) (by decide)
  have hk : K = quad 3 := field_eq hd hm ho
  rw [← hk]
  have h₅ : √(5:ℝ) ∉ K := by
    simpa using incompatible (e:=5) (k:=1) (l:=2) (t:=3) hd hm
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hn : √(2:ℝ) ∉ K := by
    simpa using incompatible (e:=2) (k:=1) (l:=1) (t:=2) hd hm
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨hK, hd, list_of_trace hd ha h₅ (fun h => (hn h).elim) (fun _ => rfl)⟩

theorem repeat_best [FiniteDimensional ℚ K] {h : ℕ}
    (ho : Orders K h) (hh : h ∣ 24) (n j : ℕ) : best K (n+24*j) = best K n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,← add_assoc, best_period (by decide : 2∣24) ?_, ih]
    intro m hm
    rcases (ho m).mp hm with rfl|rfl|rfl <;> first | assumption | decide

theorem upper_bound [FiniteDimensional ℚ K] {h n t : ℕ}
    (ho : Orders K h) (ht : 4 ≤ t)
    (hh : ∀ m, m = 4 ∨ m = 6 ∨ m = h → ∀ s, Offset n m s → s ≤ t) :
    best K n ≤ t := by
  rcases best_possible K n with hs | ⟨hs,_⟩ | ⟨m,hm,⟨_,he⟩|⟨hs,_⟩⟩
  · omega
  · omega
  · exact hh m ((ho m).mp hm) _ he
  omega

theorem savings_eight [FiniteDimensional ℚ K] (ho : Orders K 8) (j : ℕ) :
    best K (7+24*j) = 6 ∧ best K (12+24*j) = 6 := by
  rw [repeat_best ho (by decide),repeat_best ho (by decide)]
  constructor
  · refine le_antisymm (upper_bound ho (by decide) ?_) ?_
    · rintro m (rfl | rfl | rfl) s ⟨_,_⟩ <;> omega
    exact Possible.le_best (.inr (.inr ⟨8,(ho 8).mpr (.inr (.inr rfl)),
      .inl ⟨by decide,by unfold Offset; decide⟩⟩))
  refine le_antisymm (upper_bound ho (by decide) ?_) ?_
  · rintro m (rfl | rfl | rfl) s ⟨_,_⟩ <;> omega
  exact Possible.le_best (.inr (.inr ⟨6,six_admissible K,
    .inl ⟨by decide,by unfold Offset; decide⟩⟩))

theorem savings_twelve [FiniteDimensional ℚ K] (ho : Orders K 12) (j : ℕ) :
    best K (7+24*j) = 4 ∧ best K (12+24*j) = 12 := by
  rw [repeat_best ho (by decide),repeat_best ho (by decide)]
  have ha := (ho 12).mpr (.inr (.inr rfl))
  constructor
  · refine le_antisymm (upper_bound ho (by decide) ?_) ?_
    · rintro m (rfl | rfl | rfl) s ⟨_,_⟩ <;> omega
    have ht : TwinOrder 12 := ⟨by decide, 3, by decide, by decide, by decide⟩
    exact Possible.le_best (.inr (.inr ⟨12, ha,
      .inr ⟨rfl,ht,by unfold Offset; decide⟩⟩))
  refine le_antisymm (upper_bound ho (by decide) ?_) ?_
  · rintro m (rfl | rfl | rfl) s ⟨_,_⟩ <;> omega
  exact Possible.le_best (.inr (.inr ⟨12, ha,
    .inl ⟨by decide,by unfold Offset; decide⟩⟩))

/-- The signs of the two comparisons are opposite on two infinite progressions. -/
theorem reversal :
    ∃ (_ : FiniteDimensional ℚ (quad 2)) (_ : FiniteDimensional ℚ (quad 3)),
      Module.finrank ℚ (quad 2) = 2 ∧ Module.finrank ℚ (quad 3) = 2 ∧
      ∀ j : ℕ, fieldMinimum (quad 2) (7+24*j) < fieldMinimum (quad 3) (7+24*j) ∧
        fieldMinimum (quad 3) (12+24*j) < fieldMinimum (quad 2) (12+24*j) := by
  obtain ⟨h₂, hd, ha⟩ := orders_eight
  obtain ⟨h₃, he, hb⟩ := orders_twelve
  refine ⟨h₂,h₃,hd,he,?_⟩
  intro j
  obtain ⟨h₁,h₂'⟩ := savings_eight ha j
  obtain ⟨h₃',h₄⟩ := savings_twelve hb j
  unfold fieldMinimum
  omega

open Directions.Literal

/-- A conic at every size, or convex position from the explicit threshold. -/
def counts (convex : Bool) (L : IntermediateField ℚ ℝ) (n : ℕ) : Set ℕ :=
  {m | ∃ P : Finset ℂ, P.card = n ∧ (∀ x ∈ P, PointOver L x) ∧
    NoThreeCollinear P ∧
    (if convex then (∀ x ∈ P, Vertex P x) else OnConic P) ∧ (slopes P).card = m}

def better (convex : Bool) (n : ℕ) (d e : ℕ) : Prop :=
  ∃ m m', IsLeast (counts convex (quad d) n) m ∧
    IsLeast (counts convex (quad e) n) m' ∧ m < m'

theorem realized [FiniteDimensional ℚ K] {n : ℕ} {convex : Bool}
    (hd : Module.finrank ℚ K = 2) (hn : 3 ≤ n) (hc : convex = true → 60000000000000 ≤ n) :
    IsLeast (counts convex K n) (fieldMinimum K n) := by
  cases convex
  · exact jamison_field_conic_minimum K hn
  exact jamison_field_convex_minimum K (hc rfl)
    (by rw [hd, show capacity 2 = 12 by decide]; have := hc rfl; omega)

theorem geometric_reversal (convex : Bool) (j : ℕ)
    (hc : convex = true → 60000000000000 ≤ 7+24*j) :
    better convex (7+24*j) 2 3 ∧ better convex (12+24*j) 3 2 := by
  obtain ⟨_,_,h₂,h₃,h⟩ := reversal
  have ht : convex = true → 60000000000000 ≤ 12+24*j := fun hv => by have := hc hv; omega
  exact ⟨⟨_,_,realized h₂ (by omega) hc,realized h₃ (by omega) hc,(h j).1⟩,
         ⟨_,_,realized h₃ (by omega) ht,realized h₂ (by omega) ht,(h j).2⟩⟩

end FieldComparison

#print axioms FieldComparison.orders_eight
#print axioms FieldComparison.orders_twelve
#print axioms FieldComparison.savings_eight
#print axioms FieldComparison.savings_twelve
#print axioms FieldComparison.reversal
#print axioms FieldComparison.geometric_reversal
