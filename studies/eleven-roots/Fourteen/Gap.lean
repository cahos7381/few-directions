/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.Seventh
public import Fourteen.Sufficient
public import Fourteen.NoThirteen
public import Fourteen.Rigidity

/-!
# The thirteen-to-fourteen extension theorem
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen

open Complex _root_.Fourteen.Torsion
open scoped ComplexConjugate

variable {ι : Type*} {S T : Finset ι} {x y : ι → ℂ} {F G : Form} {h m : ℕ}

open Chord

theorem align_eleven (a : Sample T x y h F) (hh : 0 < h) (hc : 11 ≤ T.card)
    {i : ι} (hi : i ∈ T) (h₁ : F.Holds (-x i) (-y i)) : ∃ u v p : ℂ, Aligned F h u v p := by
  have he : Even h := by
    rcases Nat.even_or_odd h with he|he
    · exact he
    have := a.odd he
    omega
  let u := (x i)⁻¹
  let v := -(y i)⁻¹
  have hx := unit_ne (roots_unit hh (a.hx i hi))
  have hy := unit_ne (roots_unit hh (a.hy i hi))
  have hu : u ≠ 0 := inv_ne_zero hx
  have hv : v ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hy)
  have hur : u ∈ roots h := by
    rw [mem_roots hh]
    simp [u,(mem_roots hh).mp (a.hx i hi)]
  have hvr : v ∈ roots h := by
    rw [mem_roots hh]
    simp [v,he.neg_pow,(mem_roots hh).mp (a.hy i hi)]
  have hs : Scaled T x y h u v := fun j hj =>
    ⟨mul_mem_roots hh hur (a.hx j hj),mul_mem_roots hh hvr (a.hy j hj)⟩
  have b := rescale a hu hv hs
  have h₂ : (F.scale u⁻¹ v⁻¹).Holds 1 (-1) := by
    simpa [Form.scale_iff,u,v] using a.holds i hi
  have h₃ : (F.scale u⁻¹ v⁻¹).Holds (-1) 1 := by
    simpa [Form.scale_iff,u,v] using h₁
  obtain ⟨p,hp,ho,ht⟩ := normal_pole b hh (by omega) h₂ h₃
  have hr (j) (hj : j ∈ T) : (ray p (conj p)).Holds (u*x j) (v*y j) :=
    ray_iff.mpr (ht j hj)
  have toPole := Form.compare b.hi b.hj b.proper.top (by omega) hr b.holds
  have fromPole := Form.compare b.hi b.hj (pole_proper ho).top (by omega) b.holds hr
  have hrp : conj p = p := by
    have e := ray_iff.mp (toPole 1 (-1) h₂)
    linear_combination -e
  refine ⟨u,v,p,hur,hvr,hrp,hp,ho,?_,?_⟩
  · intro z w
    have he' : (F.scale u⁻¹ v⁻¹).Holds (u*z) (v*w) ↔ F.Holds z w := by
      rw [Form.scale_iff,inv_mul_cancel_left₀ hu,inv_mul_cancel_left₀ hv]
    exact he'.symm.trans (Iff.trans ⟨toPole _ _,fromPole _ _⟩ ray_iff)
  apply fourteen_real hh hrp
  apply radii_large hh hrp hp ho
  apply hc.trans
  apply card_le_card_of_injOn (fun j => u*x j) _ b.hi
  intro j hj
  exact mem_filter.mpr ⟨b.hx j hj,by
    rw [(ht j hj).partner_eq (roots_unit hh (b.hx j hj)) ho]
    exact b.hy j hj⟩

theorem align_thirteen (a : Sample T x y h F) (hh : 0 < h) (hc : T.card = 13)
    {i : ι} (hi : i ∈ T) (h₁ : F.Holds (-x i) (-y i)) : ∃ u v p : ℂ, Aligned F h u v p :=
  align_eleven a hh (by omega) hi h₁

theorem paired {u : ℂ} (hf : F.Proper) (hg : F.Mixed) (hh : 0 < h)
    (hc : 11 ≤ (dom F h).card) (hu : u ∈ dom F h) (ha : F.Holds (-u) (-value F u)) :
    (dom F h).card = 14 := by
  obtain ⟨a,b,p,g⟩ := align_eleven (graph_sample hf hg) hh hc hu ha
  have ht := g.size
  rwa [← g.domain hh,card_image_of_injective _
    (mul_right_injective₀ (unit_ne (roots_unit hh g.first)))] at ht

theorem dom_scale_le {u v : ℂ} (hh : 0 < h) (hu : u ∈ roots h) (hv : v ∈ roots h) :
    (dom (F.scale u⁻¹ v⁻¹) h).card ≤ (dom F h).card := by
  apply card_le_card_of_injOn (u⁻¹*·) _ (mul_right_injective₀ (inv_ne_zero
    (unit_ne (roots_unit hh hu)))).injOn
  intro x hx
  obtain ⟨hx,y,hy,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mul_mem_roots hh (inv_root hh hu) hx,_,
    mul_mem_roots hh (inv_root hh hv) hy,Form.scale_iff.mp he⟩

theorem scaled_unit {u x : ℂ} (hh : 0 < h) (hx : x ∈ roots h) (hu : u*x ∈ roots h) :
    u ∈ roots h := by
  rw [mem_roots hh,mul_pow,(mem_roots hh).mp hx,mul_one] at hu
  exact (mem_roots hh).mpr hu

theorem dom_gap (hh : 0 < h) (hf : F.Proper) (hg : F.Mixed) :
    (dom F h).card ≠ 13 := by
  induction h using Nat.strong_induction_on generalizing F with
  | ind h ih =>
    intro hc
    have d := graph_sample (h := h) hf hg
    have hn : ∀ x ∈ dom F h, ¬ F.Holds (-x) (-value F x) := by
      intro x hx he
      obtain ⟨u,v,p,g⟩ := align_thirteen d hh hc hx he
      have ht := g.size
      rw [← g.domain hh,card_image_of_injective _
        (mul_right_injective₀ (unit_ne (roots_unit hh g.first))),hc] at ht
      omega
    rcases Nat.even_or_odd h with he|he
    · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
      rcases Nat.even_or_odd m with hm|hm
      · have hp : 0 < m := by omega
        obtain ⟨u,v,hu,hv,hs⟩ := descend d hp hm (d.free hh hn) (by omega)
        have b := rescale d hu hv hs
        have hsub : roots m ⊆ roots (2*m) := fun x hx => by
          rw [mem_roots hh,mul_comm,pow_mul,(mem_roots hp).mp hx,one_pow]
        obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (dom F (2*m)).card by omega)
        have hu' := scaled_unit hh (d.hx z hz) (hsub (b.hx z hz))
        have hv' := scaled_unit hh (d.hy z hz) (hsub (b.hy z hz))
        have hl : dom (F.scale u⁻¹ v⁻¹) m ⊆ dom (F.scale u⁻¹ v⁻¹) (2*m) := by
          intro x hx
          obtain ⟨h₁,y,h₂,h₃⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨hsub h₁,y,hsub h₂,h₃⟩
        have hupp := (card_le_card hl).trans (dom_scale_le (F := F) hh hu' hv')
        have hlo : (dom F (2*m)).card ≤ (dom (F.scale u⁻¹ v⁻¹) m).card := by
          apply card_le_card_of_injOn (fun i => u*id i) _ b.hi
          intro i hi
          exact mem_filter.mpr ⟨b.hx i hi,_,b.hy i hi,b.holds i hi⟩
        exact (ih m (by omega) hp b.proper b.mixed) (by omega)
      obtain ⟨x,hx,he⟩ := thirteen_antipodal hm hf hg hc
      exact hn x hx he
    have := d.odd he
    omega

/-- A non-monomial projective graph has at most twelve torsion
points or exactly fourteen. -/
theorem torsion_gap (hf : F.Proper) (hm : F.Mixed) :
    (torsion F).ncard ≤ 12 ∨ (torsion F).ncard = 14 := by
  have hl := (fu hf hm).2
  obtain ⟨h,hh,he⟩ := realized hf hm
  rw [he,Set.ncard_coe_finset] at hl ⊢
  have := dom_gap hh hf hm
  omega

/-- Thirteen pairs of vertices of two regular polygons always
extend inside the same two polygons. -/
theorem complete_thirteen (a : Sample T x y h F) (hh : 0 < h) (hc : T.card = 13) :
    ∃! z : ℂ, z ∉ T.image x ∧ z ∈ roots h ∧ ∃ w ∈ roots h, F.Holds z w := by
  have hl := fourteen (graph_sample a.proper a.mixed) hh
  have hn := dom_gap hh a.proper a.mixed
  have hs : T.image x ⊆ dom F h := image_subset_iff.mpr fun i hi =>
    mem_filter.mpr ⟨a.hx i hi,_,a.hy i hi,a.holds i hi⟩
  have h₁ : (T.image x).card = 13 := (card_image_of_injOn a.hi).trans hc
  have h₂ := card_le_card hs
  have h₃ : (dom F h \ T.image x).card = 1 := by
    rw [card_sdiff_of_subset hs]
    omega
  obtain ⟨z,hz⟩ := card_eq_one.mp h₃
  have hmem (u : ℂ) : (u ∉ T.image x ∧ u ∈ roots h ∧ ∃ w ∈ roots h, F.Holds u w) ↔ u = z := by
    have hm : u ∈ dom F h \ T.image x ↔ u = z := by rw [hz,mem_singleton]
    constructor
    · rintro ⟨hn,h⟩
      exact hm.mp (mem_sdiff.mpr ⟨mem_filter.mpr h,hn⟩)
    intro h
    obtain ⟨ha,hb⟩ := mem_sdiff.mp (hm.mpr h)
    exact ⟨hb,mem_filter.mp ha⟩
  exact ⟨z,(hmem z).mpr rfl,fun u hu => (hmem u).mp hu⟩

end Fourteen
