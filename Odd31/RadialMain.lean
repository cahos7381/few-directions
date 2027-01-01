/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Radial.RadialFamilies
public import Odd31.Radial.RadialTripod
public import Odd31.FullIndex

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Radial

/-! The intrinsic marked-point test on the entire odd classification. -/

open ShortAsym
variable {P : Finset ℂ} {o x y : ℂ}

theorem asymmetric_table (hP : P ∈ asymmetric) : Balanced P 0 ∧ Separates P := by
  simp only [asymmetric,List.mem_cons,List.not_mem_nil,or_false] at hP
  rcases hP with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨(tri_good (by norm_num : (1:ℝ)<2)).balanced (by norm_num),tri_fano⟩
  · exact ⟨(tri_good g_pos).balanced (zero_lt_one.trans g_pos),triangle_gold⟩
  · exact ⟨(thorn_good r_pos).balanced (zero_lt_one.trans r_pos),thorn_radial⟩
  · exact ⟨(pent_good g_pos).balanced (by linarith [g_pos]),star⟩
  · exact ⟨tripod_balanced golden.2.2,tripod golden.2.2⟩
  · exact ⟨tripod_balanced cubic.2.2,tripod cubic.2.2⟩
  exact ⟨tripod_balanced last.2.2,tripod last.2.2⟩

theorem models (k : OddKey) : Balanced k.model 0 ∧ Separates k.model := by
  cases k with
  | family j => exact ⟨FamilyKey.balanced j,family j⟩
  | exception i =>
    change Balanced (OddKey.rep i) 0 ∧ Separates (OddKey.rep i)
    rcases List.mem_append.mp (OddKey.rep_mem i) with h|h
    · obtain ⟨q,hq,he⟩ := List.mem_map.mp h
      rw [←he]
      exact ⟨Atlas.balanced_doubled _,symmetric_table hq⟩
    exact asymmetric_table h

/-- Two points of any odd critical configuration lie in the same
automorphism orbit precisely when their signed radial profiles and
their fourth area moments at the balanced centre agree. -/
theorem orbit_iff (h : Critical P) (ho : Balanced P o) (hx : x ∈ P) (hy : y ∈ P) :
    pointOrbit P x = pointOrbit P y ↔ Agree P o x y := by
  obtain ⟨k,⟨F,hF⟩,_⟩ := classification_unique.mp h
  exact ⟨from_orbit ho hx,transfer F hF ho (models k).1 (models k).2 hx hy⟩

/-- An explicit criterion for equivalence of two point deletions. -/
theorem erase_iff (h : Critical P) (ho : Balanced P o) (hx : x ∈ P) (hy : y ∈ P) :
    (∃ F : PlaneMap, (P.erase x).image F = P.erase y) ↔
      (∀ t : ℝ, t • (x-o) + o ∈ P ↔ t • (y-o) + o ∈ P) ∧
      (∑ z ∈ P, det (x-o) (z-o)^4) = ∑ z ∈ P, det (y-o) (z-o)^4 := by
  rw [←affineClass_eq,punch_eq_orbit h hx hy,orbit_iff h ho hx hy,Agree,Set.ext_iff]
  rfl

/-- Counting marked affine classes without constructing an automorphism. -/
theorem count (h : Critical P) (ho : Balanced P o) :
    orbitCount P = (P.image (fun x => (ratios P o x,area P o x))).card := by
  apply card_image_eq_of_fibers
  intro x hx y hy
  rw [orbit_iff h ho hx hy,Prod.mk.injEq]
  rfl

end Radial

end Directions.Critical
