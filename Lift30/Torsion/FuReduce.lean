/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuMaxPair
public import Lift30.Torsion.FuAll

/-!
# Reducing every extremal graph to a real pole
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion
open scoped ComplexConjugate

variable {ι : Type*} {S T : Finset ι} {x y : ι → ℂ} {F G : Form} {h m : ℕ}

open Polar Chord

/-- An independent change of input and output phases. The cardinality
records that all possible endpoints occur. -/
structure Aligned (F : Form) (h : ℕ) (u v p : ℂ) : Prop where
  first : u ∈ roots h
  second : v ∈ roots h
  real : conj p = p
  nz : p ≠ 0
  off : ‖p‖ ≠ 1
  relation : ∀ z w, F.Holds z w ↔ Through p (u*z) (v*w)
  size : (ends h p).card = 14

theorem align (a : Sample T x y h F) (hh : 0 < h) (hc : T.card = 14) :
    ∃ u v p : ℂ, Aligned F h u v p := by
  have he : Even h := by
    rcases Nat.even_or_odd h with he|he
    · exact he
    have := a.odd he
    omega
  obtain ⟨i,hi,h₁⟩ := maximal_antipodal a hh hc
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
  refine ⟨u,v,p,hur,hvr,?_,hp,ho,?_,?_⟩
  · have e := ray_iff.mp (toPole 1 (-1) h₂)
    linear_combination -e
  · intro z w
    have he' : (F.scale u⁻¹ v⁻¹).Holds (u*z) (v*w) ↔ F.Holds z w := by
      rw [Form.scale_iff,inv_mul_cancel_left₀ hu,inv_mul_cancel_left₀ hv]
    exact he'.symm.trans (Iff.trans ⟨toPole _ _,fromPole _ _⟩ ray_iff)
  apply le_antisymm (all_bound hh hp ho)
  rw [← hc]
  apply card_le_card_of_injOn (fun j => u*x j) _ b.hi
  intro j hj
  exact mem_filter.mpr ⟨b.hx j hj,by
    rw [(ht j hj).partner_eq (roots_unit hh (b.hx j hj)) ho]
    exact b.hy j hj⟩

theorem full_align (hf : F.Proper) (hm : F.Mixed) (hc : (torsion F).ncard = 14) :
    ∃ h : ℕ, 0 < h ∧ ∃ u v p : ℂ, Aligned F h u v p := by
  obtain ⟨h,hh,hd⟩ := realized hf hm
  rw [hd,Set.ncard_coe_finset] at hc
  exact ⟨h,hh,align (graph_sample hf hm) hh hc⟩

theorem Aligned.domain {u v p : ℂ} (a : Aligned F h u v p) (hh : 0 < h) :
    (dom F h).image (u * ·) = ends h p := by
  have hu := unit_ne (roots_unit hh a.first)
  have hv := unit_ne (roots_unit hh a.second)
  ext z
  constructor
  · intro hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,w,hw,hf⟩ := mem_filter.mp hx
    have hx' := mul_mem_roots hh a.first hx
    rw [ends,mem_filter,((a.relation x w).mp hf).partner_eq (roots_unit hh hx') a.off]
    exact ⟨hx',mul_mem_roots hh a.second hw⟩
  intro hz
  obtain ⟨hx,hy⟩ := mem_filter.mp hz
  have hinv {x : ℂ} (hr : x ∈ roots h) : x⁻¹ ∈ roots h := by
    rw [mem_roots hh,inv_pow,(mem_roots hh).mp hr,inv_one]
  apply mem_image.mpr
  refine ⟨u⁻¹*z,mem_filter.mpr ⟨mul_mem_roots hh (hinv a.first) hx,v⁻¹*partner p z,
    mul_mem_roots hh (hinv a.second) hy,?_⟩,mul_inv_cancel_left₀ hu _⟩
  rw [a.relation,mul_inv_cancel_left₀ hu,mul_inv_cancel_left₀ hv]
  exact through_partner (roots_unit hh hx) a.off

end Directions.BandGap.Lift.Fu
