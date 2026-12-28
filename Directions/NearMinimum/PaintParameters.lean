module

public import Directions.NearMinimum.PaintRigid

/-!
# Independent colour choices in the upper half-plane

The fifth power maps each noncentral pentagon to a nonidentity root
of order dividing t = n/5. Choose exactly one root in each inverse
pair by the sign of the imaginary part.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pentagon

variable {t n : ℕ} {x y a g : ℂ} {f : ℂ → Bool} {D : Finset ℂ}

def upper (t : ℕ) := (puncture t).filter (fun z => 0 < z.im)

theorem inv_im (ho : Odd t) (hx : x ∈ puncture t) : (x⁻¹).im = -x.im := by
  rw [inv_eq_of_mul_eq_one_right (unit_conj (roots_unit ho.pos (mem_erase.mp hx).2)),conj_im]

theorem im_ne (ho : Odd t) (hx : x ∈ puncture t) : x.im ≠ 0 := by
  intro h
  apply inv_ne ho hx
  rw [inv_eq_of_mul_eq_one_right (unit_conj (roots_unit ho.pos (mem_erase.mp hx).2))]
  apply Complex.ext <;> simp [h]

theorem choose_upper (ho : Odd t) (hx : x ∈ puncture t) :
    x ∈ upper t ∨ x⁻¹ ∈ upper t := by
  rcases (im_ne ho hx).lt_or_gt with h|h
  · exact Or.inr (mem_filter.mpr ⟨inv_puncture ho hx,by rw [inv_im ho hx]; exact neg_pos.mpr h⟩)
  exact Or.inl (mem_filter.mpr ⟨hx,h⟩)

theorem size_upper (ho : Odd t) : 2*(upper t).card = t-1 := by
  have h : upper t ∪ (upper t).image (· ⁻¹) = puncture t := by
    refine Subset.antisymm (union_subset (filter_subset ..) (image_subset_iff.mpr ?_)) ?_
    · exact fun _ hx => inv_puncture ho (mem_filter.mp hx).1
    intro z hz
    rcases choose_upper ho hz with h|h
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_image.mpr ⟨_,h,inv_inv _⟩)
  have hd : Disjoint (upper t) ((upper t).image (· ⁻¹)) := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz'
    have h1 := (mem_filter.mp hz).2
    obtain ⟨ht,h2⟩ := mem_filter.mp hx
    rw [inv_im ho ht] at h1
    exact (neg_neg_of_pos h2).not_gt h1
  rw [← card_puncture ho.pos,← h,card_union_of_disjoint hd,
    card_image_of_injective _ inv_injective,two_mul]

theorem upper_exists (ho : Odd t) (ht : 1 < t) : (upper t).Nonempty :=
  card_pos.mp (by have := size_upper ho; omega)

def pre (x : ℂ) : ℂ :=
  if h : x ≠ 0 then (Phase.root_exists (by decide : 0 < 5) h).choose else 0

theorem pre_pow (ho : Odd t) (hx : x ∈ upper t) : (pre x)^5 = x := by
  have hn := unit_ne (roots_unit ho.pos (mem_erase.mp (mem_filter.mp hx).1).2)
  rw [pre,dite_eq_left hn]
  exact (Phase.root_exists (by decide : 0 < 5) hn).choose_spec

theorem pre_mem (ho : Odd t) (hx : x ∈ upper t) :
    pre x ∈ roots (5*t) ∧ (pre x)^5 ≠ 1 := by
  obtain ⟨hne,h⟩ := (mem_puncture ho.pos).mp (mem_filter.mp hx).1
  rw [mem_roots (Nat.mul_pos (by decide) ho.pos),pow_mul,pre_pow ho hx]
  exact ⟨h,hne⟩

/-- A subset D records the upper-half pentagons whose sign is negative. -/
def assign (g : ℂ) (D : Finset ℂ) (z : ℂ) : Bool :=
  if z^5 = 1 then standard g z
  else if 0 < (z^5).im then decide (z^5 ∉ D) else decide ((z^5)⁻¹ ∈ D)

theorem as_root (ho : Odd t) (hx : x ∈ roots (5*t)) : x^5 ∈ roots t := by
  rw [mem_roots ho.pos,← pow_mul]
  exact (mem_roots (Nat.mul_pos (by decide) ho.pos)).mp hx

theorem assign_paint (hg : IsPrimitiveRoot g 5) (ho : Odd t) (D : Finset ℂ) :
    Paint (5*t) (assign g D) := by
  constructor
  · intro x hx y hy
    rw [assign,ite_eq_left ((mem_puncture (by decide)).mp hx).2,
      assign,ite_eq_left ((mem_puncture (by decide)).mp hy).2]
    exact (standard_paint (by decide : Odd 5) hg).local_pair _ hx _ hy
  · intro x _ y _ hn he
    simp only [assign,← he,hn,ite_false]
  intro x hx hn
  have ht := (show x^5 ∈ puncture t from mem_erase.mpr ⟨hn,as_root ho hx⟩)
  have hi := inv_im ho ht
  rw [assign,ite_eq_right hn,assign,inv_pow,ite_eq_right (fun h => hn (inv_eq_one.mp h)),
    hi,inv_inv]
  rcases (im_ne ho ht).lt_or_gt with h|h
  · rw [ite_eq_right (not_lt.mpr h.le),ite_eq_left (neg_pos.mpr h)]
    simp
  rw [ite_eq_left h,ite_eq_right (not_lt.mpr (neg_nonpos.mpr h.le))]
  simp

theorem base_mem (hg : IsPrimitiveRoot g 5) : g ∈ puncture 5 := by
  refine (mem_puncture (by decide)).mpr ⟨?_,hg.pow_eq_one⟩
  have h := hg.pow_ne_one_of_pos_of_lt (show (1 : ℕ) ≠ 0 by decide) (by decide)
  rwa [pow_one] at h

theorem assign_pre (ho : Odd t) (hx : x ∈ upper t) (g : ℂ) (D : Finset ℂ) :
    assign g D (pre x) = true ↔ x ∉ D := by
  have hn := (mem_erase.mp (mem_filter.mp hx).1).1
  rw [assign,pre_pow ho hx,ite_eq_right hn,ite_eq_left (mem_filter.mp hx).2,decide_eq_true_eq]

theorem assign_fixed (hg : IsPrimitiveRoot g 5) (ho : Odd t) (ha : a ∈ upper t)
    (hs : D ⊆ (upper t).erase a) : Fixed (assign g D) g (pre a) := by
  refine ⟨by simp [assign,hg.pow_eq_one,standard],(assign_pre ho ha _ _).mpr ?_⟩
  exact fun he => (mem_erase.mp (hs he)).1 rfl


theorem agree (ho : Odd t) (hg : IsPrimitiveRoot g 5) (hf : Paint (5*t) f)
    (hfg : f g = true) (he : ∀ z ∈ upper t, f (pre z) = assign g D (pre z)) :
    ∀ z ∈ puncture (5*t), f z = assign g D z := by
  have hp := assign_paint hg ho D
  have hpg : assign g D g = true := by simp [assign,hg.pow_eq_one,standard]
  have hl (x : ℂ) (hx : x ∈ roots (5*t)) (h : x^5 ∈ upper t) :
      f x = assign g D x := by
    have h1 := (mem_erase.mp (mem_filter.mp h).1).1
    have h2 := (pre_mem ho h).1
    have h3 := (pre_pow ho h).symm
    rw [hf.constant x hx _ h2 h1 h3,hp.constant x hx _ h2 h1 h3,he _ h]
  intro z hz
  by_cases hn : z^5 = 1
  · have h := (mem_puncture (by decide : 0 < 5)).mpr ⟨(mem_erase.mp hz).1,hn⟩
    apply Bool.eq_iff_iff.mpr
    exact (by rw [← hfg, hf.local_pair _ h _ (base_mem hg)] : f z = true ↔
      z = g ∨ z*g = 1).trans (by rw [← hpg,hp.local_pair _ h _ (base_mem hg)])
  have ht := (mem_erase.mp hz).2
  rcases choose_upper ho (show z^5 ∈ puncture t from mem_erase.mpr ⟨hn,as_root ho ht⟩) with h|h
  · exact hl z ht h
  have h5 : 0 < 5*t := Nat.mul_pos (by decide) ho.pos
  have hu := hl _ (inv_mem_roots h5 ht) (by rwa [inv_pow])
  have hn' := hf.opposite z ht hn
  rw [hu] at hn'
  exact (show ∀ a b c : Bool, a ≠ c → b ≠ c → a = b by decide) _ _ _ hn' (hp.opposite z ht hn)

theorem parameterize (ho : Odd t) (hg : IsPrimitiveRoot g 5)
    (hf : Paint (5*t) f) (hf' : Fixed f g (pre a)) :
    ∃ D ⊆ (upper t).erase a, shape (5*t) f = shape (5*t) (assign g D) := by
  let D := (upper t).filter (fun u => f (pre u) = false)
  have hs : D ⊆ (upper t).erase a := by
    intro u hu
    obtain ⟨hu',he⟩ := mem_filter.mp hu
    exact mem_erase.mpr ⟨fun e => by rw [e,hf'.2] at he; contradiction,hu'⟩
  refine ⟨D,hs,shape_eq (agree ho hg hf hf'.1 ?_)⟩
  intro z hz
  rw [Bool.eq_iff_iff,assign_pre ho hz]
  simp [D,hz]

end Pentagon

end Directions
