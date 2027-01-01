/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Projection.ProjectGeneric

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.AffineConic

/-!
# A criterion including reducible conics

A sufficiently general affine projection of a set of at least six points
lies on a conic exactly in the three cases described in Generic.criterion.
A plane section is given by two independent coordinates on the set, its
affine reconstruction and one quadratic equation in those coordinates.
-/

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Finset E}
  {x y : E →ᵃ[ℝ] ℝ}

def PlaneSection (S : Finset E) : Prop :=
  ∃ f g : E →ᵃ[ℝ] ℝ, Good S f g ∧ Planar S f g ∧ OnConic (S.image (picture f g))

def TwoLines (S : Finset E) : Prop :=
  ∃ A B : Finset E, A ∪ B = S ∧ Collinear ℝ (A : Set E) ∧ Collinear ℝ (B : Set E)

theorem linear_equation (h : Collinear ℝ (S : Set E)) (x y : E →ᵃ[ℝ] ℝ) :
    ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ z ∈ S, a*x z+b*y z+c=0 := by
  obtain ⟨w,v,hh⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp h
  by_cases hn : y.linear v ≠ 0 ∨ x.linear v ≠ 0
  · refine ⟨y.linear v,-x.linear v,x.linear v*y w-y.linear v*x w,by simpa using hn,?_⟩
    intro z hz
    obtain ⟨t,ht⟩ := hh z hz
    change z = t • v + w at ht
    rw [ht,add_comm (t • v),value_add,value_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  push Not at hn
  refine ⟨1,0,-x w,by simp,?_⟩
  intro z hz
  obtain ⟨t,ht⟩ := hh z hz
  change z = t • v + w at ht
  rw [ht,add_comm (t • v),value_add,map_smul,hn.2]
  simp

theorem TwoLines.universal (h : TwoLines S) : Universal S := by
  obtain ⟨A,B,rfl,hA,hB⟩ := h
  intro x y
  obtain ⟨a,b,c,h₁,h₁'⟩ := linear_equation hA x y
  obtain ⟨d,e,f,h₂,h₂'⟩ := linear_equation hB x y
  refine ⟨a*d,a*e+b*d,b*e,a*f+c*d,b*f+c*e,c*f,?_,?_⟩
  · by_contra! hs
    obtain ⟨had,hm,hbe,_⟩ := hs
    rcases mul_eq_zero.mp had with ha|hd
    · have hb := h₁.resolve_left (not_not.mpr ha)
      have he := (mul_eq_zero.mp hbe).resolve_left hb
      have hd := h₂.resolve_right (not_not.mpr he)
      exact mul_ne_zero hb hd (by simpa [ha] using hm)
    have he := h₂.resolve_left (not_not.mpr hd)
    have hb := (mul_eq_zero.mp hbe).resolve_right he
    have ha := h₁.resolve_right (not_not.mpr hb)
    exact mul_ne_zero ha he (by simpa [hd] using hm)
  intro z hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
  have h : (a*x p+b*y p+c)*(d*x p+e*y p+f)=0 :=
    mul_eq_zero.mpr ((mem_union.mp hp).imp (h₁' p) (h₂' p))
  simp only [picture]
  linear_combination h

theorem Generic.line (g : Generic S x y) {T : Finset E} (ht : T ⊆ S)
    {a b : E} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (h : ∀ z ∈ T, orient x y a b z = 0) : Collinear ℝ (T : Set E) := by
  have h₀ := sub_ne_zero.mpr (g.clean.ne hb ha hab.symm)
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨a,b-a,?_⟩
  intro z hz
  refine ⟨(x z-x a)/(x b-x a),?_⟩
  change z = _ + a
  apply via_dual
  intro l
  have hv : (x b-x a)*(l z-l a)-(x z-x a)*(l b-l a) = 0 :=
    g.parallel a ha b hb a ha z (ht hz) (h z hz) x l.toAffineMap
  rw [map_add,map_smul,map_sub,smul_eq_mul]
  field_simp
  linear_combination hv

theorem thin_line (h : S.card ≤ 1) : Collinear ℝ (S : Set E) := by
  rcases eq_empty_or_nonempty S with rfl|⟨a,ha⟩
  · simpa using (collinear_empty ℝ (P:=E))
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨a,0,?_⟩
  intro z hz
  exact ⟨0,by simpa using (card_le_one.mp h z hz a ha)⟩

theorem Generic.split (g : Generic S x y) (h : OnConic (S.image (picture x y)))
    (hn : ¬Good S x y) : TwoLines S := by
  unfold Good at hn
  push Not at hn
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc,ht⟩ := hn
  let k := fun z => orient x y a b z
  let A := S.filter (fun z => k z = 0)
  let B := S.filter (fun z => k z ≠ 0)
  refine ⟨A,B,filter_union_filter_not_eq _ _,g.line (filter_subset ..) ha hb hab
    (fun i hi => (mem_filter.mp hi).2),?_⟩
  have hk : OnConic (S.image (picture x k)) := by
    apply conic_map h (a:=1) (b:=0) (p:=0) (c:=-(y b-y a)) (d:=x b-x a)
      (q:=x a*(y b-y a)-(x b-x a)*y a)
    · simp
    intro i _
    unfold k orient
    ring
  by_cases hB : 1 < B.card
  · obtain ⟨d,hd,e,he,hde⟩ := one_lt_card.mp hB
    obtain ⟨hd,hd'⟩ := mem_filter.mp hd
    obtain ⟨he,he'⟩ := mem_filter.mp he
    apply g.line (filter_subset ..) hd he hde
    intro f hf
    obtain ⟨hf,hf'⟩ := mem_filter.mp hf
    have heq := residual hk ha hb hc hd he hf (g.clean.ne ha hb hab)
      (g.clean.ne hb hc hbc) (g.clean.ne ha hc hac)
      (by simp [k,orient]) (by simp [k,orient]) ht hd' he' hf'
    apply mul_left_cancel₀ (sub_ne_zero.mpr (g.clean.ne hb ha hab.symm))
    unfold k orient at heq
    unfold orient
    linear_combination heq
  exact thin_line (not_lt.mp hB)

theorem PlaneSection.universal (h : PlaneSection S) : Universal S := by
  obtain ⟨_,_,_,hp,ht⟩ := h
  exact hp.universal ht

/-- Six or more points have a co-conic generic affine image precisely when
they are on a nonsingular plane conic, form three pairs with a common midpoint,
or are covered by two lines. The two lines may be skew. -/
theorem Generic.criterion (g : Generic S x y) (hn : 6 ≤ S.card) :
    OnConic (S.image (picture x y)) ↔ PlaneSection S ∨ Opposite S ∨ TwoLines S := by
  constructor
  · intro h
    by_cases hg : Good S x y
    · rcases (g.conic _ (Subset.refl _) h).classification hn hg with hp|ho
      · exact Or.inl ⟨x,y,hg,hp,h⟩
      exact Or.inr (Or.inl ho)
    exact Or.inr (Or.inr (g.split h hg))
  rintro (h|h|h) <;> exact h.universal x y

/-- This holds simultaneously on all subsets of a single finite configuration. -/
theorem criterion {E : Type} [AddCommGroup E] [Module ℝ E] (S : Finset E) :
    ∃ x y : E →ᵃ[ℝ] ℝ, Generic S x y ∧ ∀ T ⊆ S, 6 ≤ T.card →
      (OnConic (T.image (picture x y)) ↔ PlaneSection T ∨ Opposite T ∨ TwoLines T) := by
  obtain ⟨x,y,h⟩ := exists_generic S
  exact ⟨x,y,h,fun _ ht => (h.mono ht).criterion⟩


/-- In particular, a general-position co-conic image of seven or more points
lifts to an affine copy of exactly that image. -/
theorem Generic.seven (g : Generic S x y) (hn : 7 ≤ S.card)
    (hg : General (S.image (picture x y))) (ht : OnConic (S.image (picture x y))) :
    Planar S x y :=
  (g.conic _ (Subset.refl _) ht).seven hn (good_of_picture g.inj hg)

/-- The equivalent formulation quantifying over all affine projections. -/
theorem all_views {E : Type} [AddCommGroup E] [Module ℝ E] {S : Finset E} (hn : 6 ≤ S.card) :
    Universal S ↔ PlaneSection S ∨ Opposite S ∨ TwoLines S := by
  obtain ⟨x,y,h⟩ := exists_generic S
  exact ⟨fun hu => (h.criterion hn).mp (hu x y),
    fun hu => h.conic _ (Subset.refl _) ((h.criterion hn).mpr hu)⟩

end Directions.BandGap.Lift.AffineConic
