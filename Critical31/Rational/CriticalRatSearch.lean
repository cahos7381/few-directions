/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Rational.CriticalRatVector

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Completeness of the finite search for a real singleton window. -/

namespace IndexedSpokes

namespace RatWindow


variable {C : IndexedSpokes} {l : ℤ} {w : ℕ → ℂ} {f : ℕ → V} {i m n : ℕ}
  {x : ℂ} {a : V} {S : List (V × V)} {p : Plan}

def Fits (w : ℕ → ℂ) (f : ℕ → V) (m : ℕ) := ∀ i, i < m → (f i).At (w i)

theorem Fits.fixed (h : Fits w f m) (hx : x ∈ fixedLabels w i m) :
    ∃ a ∈ RatWindow.fixed f i m, a.At x := by
  obtain ⟨k,hk,he⟩ := List.mem_flatMap.mp hx
  obtain ⟨t,ht,hk'⟩ := List.mem_range'.mp hk
  rw [one_mul] at hk'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl
  · exact ⟨_,List.mem_flatMap.mpr ⟨k,hk,List.mem_cons_self⟩,
      (h (k-1) (by omega)).add (h k (by omega))⟩
  exact ⟨_,List.mem_flatMap.mpr ⟨k,hk,by simp⟩,h k (by omega)⟩

theorem Fits.sums (h : Fits w f n) (hm : m < n) (hx : x ∈ sumLabels w i m) :
    ∃ a ∈ RatWindow.sums f i m, a.At x := by
  rcases List.mem_append.mp hx with h₁|h₁
  · obtain ⟨a,ha,he⟩ := Fits.fixed (fun i hi => h i (hi.trans hm)) h₁
    exact ⟨a,List.mem_append_left _ ha,he⟩
  obtain rfl := List.mem_singleton.mp h₁
  exact ⟨_,List.mem_append_right _ (List.mem_singleton_self _),
    (h (m-1) (by omega)).add (h _ hm)⟩

theorem Fits.lines (h : Fits w f m) (hi : i < m) (hx : x ∈ linesTo w i m) :
    ∃ a ∈ RatWindow.lines f i m, a.At x := by
  rcases List.mem_append.mp hx with h₁|h₁
  · obtain ⟨a,ha,he⟩ := h.fixed h₁
    exact ⟨a,List.mem_append_left _ ha,he⟩
  obtain rfl := List.mem_singleton.mp h₁
  exact ⟨_,List.mem_append_right _ (List.mem_singleton_self _),
    (h (m-1) (by omega)).sub (h _ hi)⟩

theorem Fits.push (h : Fits w f m) (ha : a.At (w m)) : Fits w (RatWindow.push f m a) (m+1) := by
  intro i hi
  by_cases he : i=m
  · simpa only [RatWindow.push,he,ite_true] using ha
  simp only [RatWindow.push,he,ite_false]
  exact h _ (by omega)

theorem Fits.targets (H : C.SingleWindow l w) (h : Fits w f m)
    (hl : 4 ≤ m) (hm : m < 9) (hn : Directions.turn (w 0) (w 1) (w 2) ≠ 0) :
    ∃ a ∈ RatWindow.targets f m, a.At (w m) := by
  obtain ⟨j,hj,hj',u,hu,v,hv,hd,he⟩ :=
    H.extend m false hl hm (fun he => by contradiction) hn
  obtain ⟨r,hr,hr'⟩ := h.lines (show m-2 < m by omega) hu
  obtain ⟨s,hs,hs'⟩ := h.lines (show j < m by omega) hv
  rw [he]
  refine ⟨_,?_,(h (m-2) (by omega)).hit (h j (by omega)) hr' hs' hd⟩
  exact List.mem_flatMap.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr hj,
    bne_iff_ne.mpr hj'⟩,List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨s,hs,rfl⟩⟩⟩

theorem Fits.onList (h : Fits w f (m+1)) (ha : a.At x)
    (hh : ∃ u ∈ sumLabels w i m, det x u = 0) : RatWindow.onList a (RatWindow.sums f i m) = true := by
  obtain ⟨u,hu,he⟩ := hh
  obtain ⟨b,hb,hb'⟩ := h.sums (by omega) hu
  exact List.any_eq_true.mpr ⟨b,hb,beq_iff_eq.mpr (ha.cross_zero hb' he)⟩

theorem Fits.allowed (H : C.SingleWindow l w) (h : Fits w f (m+1))
    (hl : 4 ≤ m) (hm : m < 9) : RatWindow.allowed f m = true := by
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

theorem verify_sound (H : C.SingleWindow l w) (hn : Directions.turn (w 0) (w 1) (w 2) ≠ 0)
    (h : Fits w f m) (hv : verify S n f m p = true) :
    ∃ t ∈ S, t.1.At (w 4) ∧ t.2.At (w 5) := by
  induction n generalizing f m p with
  | zero => simp [verify] at hv
  | succ n ih =>
    cases p with
    | done =>
      simp only [verify,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at hv
      obtain ⟨hm,t,ht,h₁,h₂⟩ := hv
      exact ⟨t,ht,(h _ (by omega)).transfer h₁,(h _ (by omega)).transfer h₂⟩
    | step children =>
      simp only [verify,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hv
      obtain ⟨⟨⟨hl,hm⟩,h₁⟩,h₂⟩ := hv
      obtain ⟨a,ha,hw⟩ := h.targets H hl hm hn
      have he := h₁ _ ha
      rw [(h.push hw).allowed H hl hm,Bool.not_true,Bool.false_or] at he
      obtain ⟨t,ht,ht'⟩ := List.any_eq_true.mp he
      exact ih (h.push (hw.transfer ht')) (h₂ t ht)

end RatWindow

end IndexedSpokes

end Directions.Critical
