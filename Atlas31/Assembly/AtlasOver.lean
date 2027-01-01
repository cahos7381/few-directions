/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Models.AtlasAcceptance
public import Atlas31.Assembly.AtlasFrame

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Atlas

/-! Coordinate fields of the symmetric representatives. -/

open Complex Arithmetic

variable {K : IntermediateField ℚ ℝ} {d : ℕ} {q : Spec} {v : V}

def xUnit : V := ⟨1,0,0,0,1⟩
def yUnit : V := ⟨0,0,1,0,1⟩

/-- A frame and, in the irrational cases, an actual occurrence of the radical. -/
def fieldTest (q : Spec) : Bool :=
  (([1,2,3,5] : List ℕ).contains q.1) &&
  (decide (xUnit ∈ q.2.flatten)) && (decide (yUnit ∈ q.2.flatten)) &&
  (q.1 == 1 || q.2.flatten.any fun v => v.good && (v.xb != 0 || v.yb != 0))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem fieldTests : specs.all fieldTest = true := by decide +kernel

theorem fieldData (hq : q ∈ specs) :
    q.1 ∈ ([1,2,3,5] : List ℕ) ∧ xUnit ∈ q.2.flatten ∧ yUnit ∈ q.2.flatten ∧
      (q.1 = 1 ∨ ∃ v ∈ q.2.flatten, v.good = true ∧ (v.xb ≠ 0 ∨ v.yb ≠ 0)) := by
  have ht := List.all_eq_true.mp fieldTests q hq
  simpa only [fieldTest,List.contains_iff_mem,Bool.and_eq_true,decide_eq_true_eq,
    Bool.or_eq_true,beq_iff_eq,List.any_eq_true,bne_iff_ne,and_assoc] using ht

theorem V.pointOver (v : V) (h : Real.sqrt d ∈ K) : PointOver K (v.eval d) :=
  ⟨K.div_mem (K.add_mem (K.intCast_mem _) (K.mul_mem (K.intCast_mem _) h)) (K.intCast_mem _),
   K.div_mem (K.add_mem (K.intCast_mem _) (K.mul_mem (K.intCast_mem _) h)) (K.intCast_mem _)⟩

theorem V.in_model (hv : v ∈ q.2.flatten) : v.eval q.1 ∈ model q :=
  mem_insert_of_mem (mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩)))

theorem model_over (h : Real.sqrt q.1 ∈ K) : Over K (model q) := by
  apply of_coordinates
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · exact ⟨by simp,by simp⟩
  rcases mem_union.mp hz with hz|hz
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    exact v.pointOver h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  exact ⟨K.neg_mem (v.pointOver h).1,K.neg_mem (v.pointOver h).2⟩

private theorem recover {a b c : ℤ} {t : ℝ}
    (h : ((a:ℝ) + b*t)/c ∈ K) (hb : b ≠ 0) (hc : (c:ℝ) ≠ 0) : t ∈ K := by
  have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  have h' := K.div_mem (K.sub_mem (K.mul_mem h (K.intCast_mem c)) (K.intCast_mem a))
    (K.intCast_mem b)
  rwa [div_mul_cancel₀ _ hc,add_sub_cancel_left,mul_div_cancel_left₀ _ hb'] at h'

theorem model_frame (hq : q ∈ specs) :
    Over K (model q) ↔ ∀ z ∈ model q, PointOver K z := by
  obtain ⟨_,hx,hy,_⟩ := fieldData hq
  apply over_frame (mem_insert_self ..)
  · have he : xUnit.eval q.1 = 1 := by apply Complex.ext <;> simp [V.eval,xUnit]
    rw [←he]
    exact V.in_model hx
  left
  have he : yUnit.eval q.1 = I := by apply Complex.ext <;> simp [V.eval,yUnit]
  rw [←he]
  exact V.in_model hy

/-- The radicand is necessary as well as sufficient. The value one
designates representatives that already have rational coordinates. -/
theorem model_field (hq : q ∈ specs) : Over K (model q) ↔ Real.sqrt q.1 ∈ K := by
  refine ⟨fun h => ?_,model_over⟩
  rcases (fieldData hq).2.2.2 with he|⟨v,hv,hg,hn⟩
  · simp [he]
  have hp := (model_frame hq).mp h _ (V.in_model hv)
  rcases hn with hx|hy
  · exact recover hp.1 hx (V.den_ne hg)
  exact recover hp.2 hy (V.den_ne hg)

end Atlas

end Directions.Critical
