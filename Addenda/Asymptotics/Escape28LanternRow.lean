module

public import Addenda.Asymptotics.Escape28LanternMean

/-!
# A stationary readable row with at least three velocities is simple in speed

The equality of cell probabilities is a consequence of joint space and
time stationarity with the companion chosen equivariantly. Coincident
labels are included in the conclusion.
-/

@[expose] public section
noncomputable section

open Finset MeasureTheory
open scoped Classical

namespace Directions.BandGap.Escape28.Clock.Row

variable {α Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {R : Row α} {f : α → α}
    {x y z : α}

def Tracks (R : Row α) (f : α → α) :=
  ∀ x ∈ R.live, (∃ u ∈ R.live, x ≠ u ∧ R.v x = R.v u) →
    f x ∈ R.live ∧ x ≠ f x ∧ R.v x = R.v (f x)

def Three (R : Row α) :=
  ∃ a ∈ R.live, ∃ b ∈ R.live, ∃ c ∈ R.live, R.v a ≠ R.v b ∧ R.v a ≠ R.v c ∧ R.v b ≠ R.v c

theorem Three.others (h : R.Three) (x : α) :
    ∃ y ∈ R.live, ∃ z ∈ R.live, R.v x ≠ R.v y ∧ R.v x ≠ R.v z ∧ R.v y ≠ R.v z := by
  obtain ⟨a,ha,b,hb,c,hc,h₁,h₂,h₃⟩ := h
  by_cases h : R.v x = R.v a
  · exact ⟨b,hb,c,hc,h.symm ▸ h₁,h.symm ▸ h₂,h₃⟩
  by_cases h' : R.v x = R.v b
  · exact ⟨a,ha,c,hc,h,h'.symm ▸ h₃,h₂⟩
  exact ⟨a,ha,b,hb,h,h',h₁⟩

theorem witness (hf : R.Tracks f) (ht : R.Three) (hi : ¬ Set.InjOn R.v R.live) :
    ∃ K L : ℕ, ∃ i j : ℤ, R.Cell f K L i j := by
  unfold Set.InjOn at hi
  push Not at hi
  obtain ⟨x,hx,a,ha,he,hn⟩ := hi
  obtain ⟨hu,hm,hv⟩ := hf x hx ⟨a,ha,hn,he⟩
  obtain ⟨y,hy,z,hz,h₁,h₂,h₃⟩ := ht.others x
  let i := ⌊R.meet x y⌋
  let j := ⌊R.place x y⌋
  let w (p : α) := |R.u p-i*R.v p-j|
  let d (p q : α) := |R.meet p q-i|
  let F : Finset ℝ := {|R.v x|,|R.v y|,|R.v z|,w x,w (f x),w y,w z,
    d x y,d x z,d y z,d (f x) y,d (f x) z}
  have hF : F.Nonempty := ⟨_,mem_insert_self ..⟩
  obtain ⟨L,hL⟩ := exists_nat_ge (F.sup' hF id)
  have h (r : ℝ) (hr : r ∈ F) : r ≤ L := (le_sup' id hr).trans hL
  have hxf : |R.v (f x)| ≤ L := by rw [← hv]; exact h _ (by simp [F])
  refine ⟨R.lab i L,L,i,j,le_rfl,x,y,z,⟨⟨Int.floor_le _,Int.lt_floor_add_one _⟩,
    ⟨Int.floor_le _,Int.lt_floor_add_one _⟩,
    ⟨hx,h _ ?_,h (w x) ?_⟩,⟨hu,hxf,h (w (f x)) ?_⟩,
    ⟨hy,h _ ?_,h (w y) ?_⟩,⟨hz,h _ ?_,h (w z) ?_⟩,hm,hv,
    ⟨h₁,h (d x y) ?_⟩,⟨h₂,h (d x z) ?_⟩,⟨h₃,h (d y z) ?_⟩,
    ⟨hv ▸ h₁,h (d (f x) y) ?_⟩,⟨hv ▸ h₂,h (d (f x) z) ?_⟩⟩⟩ <;> simp [F]

variable [Nonempty α] {X : Ω → Row α} {g : Ω → α → α}

def Stationary (μ : Measure Ω) (X : Ω → Row α) (g : Ω → α → α) :=
  ∀ K L : ℕ, ∀ i j : ℤ, MeasurableSet {w | (X w).Cell (g w) K L i j} ∧
    μ {w | (X w).Cell (g w) K L i j} = μ {w | (X w).Cell (g w) K L 0 0}

theorem velocity_simple (hr : ∀ᵐ w ∂μ, (X w).CanRead) (hd : Tight μ X)
    (hf : ∀ᵐ w ∂μ, (X w).Tracks (g w)) (hs : Stationary μ X g) :
    ∀ᵐ w ∂μ, (X w).Three → Set.InjOn (X w).v (X w).live := by
  have h₀ (K L : ℕ) : μ {w | (X w).Cell (g w) K L 0 0} = 0 := by
    have hu := zero_event (f:=g) (K:=K) (L:=L) hr hd
      (fun c => (hs _ _ c.1 c.2).1) (fun c => ?_)
    · simpa [event] using hu
    simp only [event,measureReal_def,Nat.cast_zero]
    rw [(hs K L c.1 c.2).2]
  have h₁ : ∀ᵐ w ∂μ, ∀ K L : ℕ, ∀ i j : ℤ, ¬(X w).Cell (g w) K L i j := by
    simp only [ae_all_iff]
    intro K L i j
    rw [ae_iff]
    simp only [not_not]
    exact (hs K L i j).2.trans (h₀ K L)
  filter_upwards [hf,h₁] with w hw hx
  intro ht
  by_contra hn
  obtain ⟨K,L,i,j,hg⟩ := witness hw ht hn
  exact hx K L i j hg

end Directions.BandGap.Escape28.Clock.Row
