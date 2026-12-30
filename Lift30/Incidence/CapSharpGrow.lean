/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapSharpRay

/-!
# A gapless interval below the sharp upper count

At each stage the new pair can use either a fresh or a previously used
axis. All the other directions of its fan can be made fresh.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.BandGap.Lift.CapSharp

open LinearBound
variable {C P : Finset ℂ} {p : ℂ} {r : ℝ} {k δ : ℕ}

theorem unused_axis (hs : SymmetricAtZero P) (hz : 0 ∉ P) (hn : 2 ≤ P.card)
    (hm : P.card ≤ (lines P).card) : ∃ d ∈ codes P, d ∉ P.image code := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < P.card by omega)
  have hh : (P.image code).card < P.card := by
    refine lt_of_le_of_ne card_image_le ?_
    intro he
    have he' := card_image_iff.mp he (hs x hx) hx (code_neg x)
    exact hz (neg_eq_self.mp he' ▸ hx)
  rw [card_lines] at hm
  exact exists_mem_notMem_of_card_lt_card (hh.trans_le hm)

theorem choose_axis (hs : SymmetricAtZero P) (hz : 0 ∉ P) (hg : General P)
    (hn : 2 ≤ P.card) (hm : P.card ≤ (lines P).card) (hr : 0 < r)
    {a : ℕ} (ha : a ≤ 1) :
    ∃ p, p ≠ 0 ∧ p ∉ P ∧ ‖p‖ < r ∧ General (insert (-p) (insert p P)) ∧
      (lines (insert (-p) (insert p P))).card + a = (lines P).card + P.card + 1 := by
  by_cases h : a=0
  · obtain ⟨p,hp,hf⟩ := fresh_open (insert 0 P) (Metric.isOpen_ball (x := (0 : ℂ)) (ε := r))
      ⟨0,Metric.mem_ball_self hr⟩
    rw [Metric.mem_ball,dist_zero_right] at hp
    obtain ⟨hp',hu,_⟩ := pair_notMem hs hf
    exact ⟨p,hp',hu,hp,general_pair hg hs hz hf,by rw [h,add_zero,pair_count hs hz hf]⟩
  obtain ⟨d,hc,hd⟩ := unused_axis hs hz hn hm
  obtain ⟨p,hp,hl,rfl,hf⟩ := ray_fresh hz hr hc hd
  obtain ⟨hu,he⟩ := radial_pair hg hs hp hc hf
  exact ⟨p,hp,hf.1,hl,hu,by omega⟩

structure Growth (C P : Finset ℂ) (k δ : ℕ) (r : ℝ) : Prop where
  data : Extended C P k
  general : General P
  small : ∀ x ∈ P, x ∉ C → ‖x‖ < r
  count : (lines P).card + δ = ceiling C k
  rich : P.card ≤ (lines P).card

theorem grow (hs : SymmetricAtZero C) (hz : 0 ∉ C) (hg : General C)
    (hn : 2 ≤ C.card) (hm : C.card ≤ (lines C).card) (hr : 0 < r) (hd : δ ≤ k) :
    ∃ P, Growth C P k δ r := by
  induction k generalizing δ with
  | zero =>
    have h : δ=0 := by omega
    exact ⟨C,⟨hs,hg,hs,hz,Subset.refl _,by simp⟩,hg,fun _ hx h => (h hx).elim,
      by simp [h,ceiling],hm⟩
  | succ k ih =>
    obtain ⟨P,g⟩ := ih (show δ-1 ≤ k by omega)
    let a := δ-(δ-1)
    obtain ⟨p,hp,hu,hl,hg',he⟩ := choose_axis g.data.symm g.data.zero g.general
      (hn.trans (card_le_card g.data.sub)) g.rich hr (show a ≤ 1 by unfold a;omega)
    have hn' : -p ∉ insert p P := by
      intro h
      rcases mem_insert.mp h with h|h
      · exact hp (neg_eq_self.mp h)
      exact hu (by simpa using g.data.symm _ h)
    have hc := g.data.card
    have hq : (insert (-p) (insert p P)).card = P.card+2 := by
      rw [card_insert_of_notMem hn',card_insert_of_notMem hu]
    refine ⟨_,⟨hs,hg,?_,?_,g.data.sub.trans ((subset_insert ..).trans (subset_insert ..)),
      by omega⟩,hg',?_,?_,?_⟩
    · intro x hx
      simp only [mem_insert] at hx ⊢
      rcases hx with rfl|rfl|hx
      · simp
      · exact Or.inl rfl
      exact Or.inr (Or.inr (g.data.symm x hx))
    · simp [g.data.zero,hp.symm,Ne.symm (neg_ne_zero.mpr hp)]
    · intro x hx hn
      simp only [mem_insert] at hx
      rcases hx with rfl|rfl|hx
      · rwa [norm_neg]
      · exact hl
      exact g.small _ hx hn
    · rw [ceiling_step]
      have := g.count
      unfold a at he
      omega
    have := g.rich
    unfold a at he
    omega

end Directions.BandGap.Lift.CapSharp
