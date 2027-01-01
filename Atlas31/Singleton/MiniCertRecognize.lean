/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Singleton.SingleMiniInput
public import Critical31.Rational.CriticalRatApply
public import Atlas31.Assembly.AtlasRawListed

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes.RatWindow.Mini

/-! The four-spoke three-row configuration has no four consecutive
collinear points. Exclude it separately by its explicit shear. -/

theorem small_row (w : ℕ → ℂ) (h₀ : w 0 = 1) (h₁ : w 1 = Complex.I)
    (h₂ : w 2 = ⟨-1/2,1/2⟩) (h₃ : w 3 = ⟨-2,1⟩) :
    Tricolumnar (miniShape 4 w) := by
  let F := changeAxes 1 0 1 1 0 0 (by norm_num)
  have ho : F 0 = 0 := by apply Complex.ext <;> simp [F]
  have ha : F (w 0) = spoke 1 := by
    rw [h₀]
    apply Complex.ext <;> norm_num [F,spoke]
  have hb : F (w 1) = spoke 0 := by
    rw [h₁]
    apply Complex.ext <;> norm_num [F,spoke]
  have hc : F (w 2) = -((1/2:ℝ) • (1:ℂ)) := by
    rw [h₂]
    apply Complex.ext <;> norm_num [F]
  have hd : F (w 3) = -spoke 2 := by
    rw [h₃]
    apply Complex.ext <;> norm_num [F,spoke]
  have he : row 3 = {spoke 2,spoke 1,spoke 0} := by
    norm_num [row,range_add_one]
  have hf : arm (halves 0 1) = {(1/2:ℝ) • (1:ℂ)} := by
    norm_num [arm,halves]
  refine ⟨F,3,0,1,by decide,?_⟩
  change (doubled [w 0,w 1,w 2,w 3].toFinset).image F = _
  rw [doubled_image ho,rowModel,model,he,hf]
  simp only [List.toFinset_cons,List.toFinset_nil,image_insert,image_empty,ha,hb,hc,hd]
  ext z
  simp only [doubled,image_union,image_insert,image_singleton,image_empty,neg_neg,
    mem_insert,mem_union,mem_singleton,notMem_empty,or_false]
  tauto

variable {C : IndexedSpokes} {l : ℤ} {w : ℕ → ℂ} {f : ℕ → V} {m i j : ℕ}

def direct (v : V) (p : Atlas.V) : Bool :=
  p.xb == 0 && p.yb == 0 && v.matchesAt ⟨p.xa,p.ya,p.den⟩

theorem direct_sound {v : V} {p : Atlas.V} {z : ℂ} (hv : v.At z)
    (hc : direct v p = true) (d : ℕ) : z = p.eval d := by
  simp only [direct,Bool.and_eq_true,beq_iff_eq] at hc
  rw [←(hv.transfer hc.2).eval_eq]
  simp [V.eval,Atlas.V.eval,hc.1.1,hc.1.2]

def agree (m : ℕ) (f : ℕ → V) (W : List Atlas.V) : Bool :=
  decide (m=W.length) &&
  (List.range m).all fun i => direct (f i) (W[i]?.getD default)

theorem agree_sound {W : List Atlas.V} (h : Fits w f m) (hc : agree m f W = true) (d : ℕ) :
    (List.range m).map w = W.map (Atlas.V.eval d) := by
  simp only [agree,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at hc
  apply List.ext_getElem (by simp [hc.1])
  intro i hi _
  simp only [List.length_map,List.length_range] at hi
  have hh := hc.2 i hi
  rw [List.getElem?_eq_getElem (hi.trans_eq hc.1),Option.getD_some] at hh
  rw [List.getElem_map,List.getElem_range,List.getElem_map]
  exact direct_sound (h _ hi) hh d

def recognize (m : ℕ) (f : ℕ → V) (i : ℕ) : Bool :=
  match Atlas.raw[i]? with
  | none => false
  | some q => agree m f q.2.flatten

theorem recognize_sound (h : Fits w f m) (hc : recognize m f i = true) :
    Atlas.Listed Atlas.singles (miniShape m w) := by
  unfold recognize at hc
  split at hc
  · contradiction
  next q he =>
    rw [miniShape,agree_sound h hc q.1]
    exact Atlas.raw_listed q (List.mem_of_getElem? he)

end IndexedSpokes.RatWindow.Mini

end Directions.Critical
