/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Singleton.MiniCertStop

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes.RatWindow.Mini

/-! Finite extension for a complete rational window of at most eight rays. -/

variable {C : IndexedSpokes} {l : ℤ} {w : ℕ → ℂ} {f : ℕ → V} {i m n : ℕ}
  {aa : Bool} {x : ℂ} {z u : V} {a₀ r₀ a₁ : ℝ}

def lead (f : ℕ → V) (m : ℕ) (aa : Bool) :=
  if aa then [f (m-1)] else lines f (m-2) m

def choices (f : ℕ → V) (m : ℕ) (aa : Bool) : List V :=
  ((List.range 3).filter (fun j => j != m-2)).flatMap fun j =>
    (lead f m aa).flatMap fun u =>
      (lines f j m).map fun v => V.hit (f (m-2)) (f j) u v

theorem lead_complete (h : Fits w f m) (hl : 4 ≤ m) (hx : x ∈ leadLines w m aa) :
    ∃ a ∈ lead f m aa, a.At x := by
  cases aa
  · exact h.lines (show m-2 < m by omega) hx
  obtain rfl := List.mem_singleton.mp (show x ∈ [w (m-1)] from hx)
  exact ⟨_,List.mem_singleton_self _,h _ (by omega)⟩

theorem choice_exists (H : C.SingleMini l w) (h : Fits w f m)
    (hl : 4 ≤ m) (hm : m < C.s) (ha : aa = true → C.AllA)
    (hn : Directions.turn (w 0) (w 1) (w 2) ≠ 0) :
    ∃ a ∈ choices f m aa, a.At (w m) := by
  obtain ⟨j,hj,hj',u,hu,v,hv,hd,he⟩ := H.extend m aa hl hm ha hn
  obtain ⟨r,hr,hr'⟩ := lead_complete h hl hu
  obtain ⟨s,hs,hs'⟩ := h.lines (show j < m by omega) hv
  rw [he]
  refine ⟨_,?_,(h (m-2) (by omega)).hit (h j (by omega)) hr' hs' hd⟩
  exact List.mem_flatMap.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj,
    bne_iff_ne.mpr hj'⟩,List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨s,hs,rfl⟩⟩⟩

theorem allowed_true (H : C.SingleMini l w) (h : Fits w f (m+1))
    (hl : 4 ≤ m) (hm : m < C.s) : RatWindow.allowed f m = true := by
  have ht := h m (by omega)
  simp only [RatWindow.allowed,Bool.and_eq_true,List.all_eq_true,List.mem_range]
  refine ⟨⟨⟨ht.above (H.height _ (by omega) hm),
    (h _ (by omega)).ordered ht (H.order _ _ (by omega) hm)⟩,?_⟩,?_⟩
  · intro i hi
    exact h.onList ((h _ (by omega)).add ht) (H.sums i m (by omega) hm)
  intro i hi
  simp only [Bool.or_eq_true]
  have hu := (h i (by omega)).sub ht
  cases hh : (f i - f m).inside (f m) with
  | false => exact Or.inl rfl
  | true => exact Or.inr (h.onList hu (H.diffs _ _ _ hi le_rfl hm (hu.inside ht hh)))

inductive Tree where
  | node (test : Test) (children : List (V × Tree))

def verify (aa : Bool) : ℕ → (ℕ → V) → ℕ → Tree → Bool
  | 0, _, _, _ => false
  | n+1, f, m, .node test children =>
    pass f m test &&
    (decide (8 ≤ m) ||
      ((choices f m aa).all (fun a =>
        !allowed (push f m a) m || children.any (fun c => a.matchesAt c.1)) &&
       children.all (fun c => verify aa n (push f m c.1) (m+1) c.2)))

theorem verify_sound {p : Tree} (H : C.SingleMini l w) (ha : aa=true → C.AllA)
    (hn : Directions.turn (w 0) (w 1) (w 2) ≠ 0)
    (h : Fits w f m) (hl : 4 ≤ m) (hm : m ≤ C.s) (hv : verify aa n f m p = true) :
    Atlas.Listed Atlas.singles (miniShape C.s w) := by
  induction n generalizing f m p with
  | zero => simp [verify] at hv
  | succ n ih =>
    obtain ⟨test,children⟩ := p
    rw [verify,Bool.and_eq_true] at hv
    rcases hm.eq_or_lt with rfl|hm
    · exact pass_sound H h hv.1
    have he := hv.2
    rw [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,List.all_eq_true,List.all_eq_true] at he
    obtain ⟨h₁,h₂⟩ := he.resolve_left (hm.trans_le H.high).not_ge
    obtain ⟨a,ha',hw⟩ := choice_exists H h hl hm ha hn
    have hh := h₁ _ ha'
    rw [allowed_true H (h.push hw) hl hm,Bool.not_true,Bool.false_or] at hh
    obtain ⟨t,ht,ht'⟩ := List.any_eq_true.mp hh
    exact ih (h.push (hw.transfer ht')) (by omega) hm (h₂ t ht)

theorem initial_fits (W : C.SingleMini l w)
    (h₀ : C.Rec l a₀ r₀) (h₁ : C.Rec (l+1) a₁ 1)
    (hz : z.At ⟨-r₀,a₀⟩) (hu : u.At ⟨-a₁*r₀,a₁*a₀-1⟩)
    (hn : a₀-r₀ ≠ 1) :
    Fits w (initial z u) 4 ∧ Directions.turn (w 0) (w 1) (w 2) ≠ 0 := by
  have hw := (W.rec_iff 0 a₀ r₀).mp (by simpa using h₀)
  have hy := (W.rec_iff 1 a₁ 1).mp (by simpa using h₁)
  have he : w 2 = ⟨-r₀,a₀⟩ := by
    change w 2 = a₀ • w 1 - r₀ • w 0 at hw
    rw [hw,W.first,W.second]
    apply Complex.ext <;> simp
  have he' : w 3 = ⟨-a₁*r₀,a₁*a₀-1⟩ := by
    change w 3 = a₁ • w 2 - (1:ℝ) • w 1 at hy
    rw [hy,W.second,he]
    apply Complex.ext <;>
      simp only [Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,
        Complex.I_re,Complex.I_im] <;> ring
  constructor
  · intro i hi
    have hh : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases hh with rfl|rfl|rfl|rfl
    · rw [W.first]
      constructor <;> norm_num [initial]
    · rw [W.second]
      constructor <;> norm_num [initial]
    · rw [he];exact hz
    rw [he'];exact hu
  rw [W.first,W.second,he]
  intro hc
  simp only [Directions.turn,det,Complex.sub_re,Complex.sub_im,Complex.I_re,Complex.I_im,
    Complex.one_re,Complex.one_im] at hc
  exact hn (by linarith)

theorem by_tree {p : Tree} (H : C.SingleMini l w) (ha : aa=true → C.AllA)
    (h₀ : C.Rec l a₀ r₀) (h₁ : C.Rec (l+1) a₁ 1)
    (hv : verify aa 5 (initial z u) 4 p = true)
    (hz : z.At ⟨-r₀,a₀⟩) (hu : u.At ⟨-a₁*r₀,a₁*a₀-1⟩)
    (hn : a₀-r₀ ≠ 1) : Atlas.Listed Atlas.singles (miniShape C.s w) := by
  obtain ⟨hf,ht⟩ := initial_fits H h₀ h₁ hz hu hn
  exact verify_sound H ha ht hf le_rfl H.low hv

end IndexedSpokes.RatWindow.Mini

end Directions.Critical
