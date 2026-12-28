module

public import Directions.Occupancy.ViewRow

/-!
# Common records force a conic through an anchor even for different observer sets
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid

variable {P S O A B : Finset ℂ} {i j k L b : ℕ} {I : Finset ℕ} {p q : ℂ}

namespace Board

variable {D : Finset ℝ} (a : Board S P D)

theorem matched (hp : p ∈ P) (hq : q ∈ P) (hi : i+2 < S.card) (hj : j+2 < S.card)
    (hm : a.Fits L p i) (hn : a.Fits L q j) (he : a.record L i p = a.record L j q) :
    Matches (a.g.v i) (a.g.v (i+1)) (a.g.v (i+2))
      (a.g.v j) (a.g.v (j+1)) (a.g.v (j+2)) p q := by
  simp only [record,Prod.mk.injEq] at he
  obtain ⟨h₁,h₂,h₃⟩ := he
  obtain ⟨⟨h₄,h₅,h₆⟩,h₇,h₈⟩ := hm
  obtain ⟨⟨h₉,h₁₀,h₁₁⟩,h₁₂,h₁₃⟩ := hn
  have he : a.index p (i+1)/L = a.index q (j+1)/L := by rw [←h₇,h₁,h₁₂]
  have he' : a.index p (i+2)/L = a.index q (j+2)/L := by rw [←h₈,he,h₁₃]
  exact ⟨parallel (a.side hp (by omega) h₄) (a.side hq (by omega) h₉)
      (rank_inj _ (a.here hp (by omega) h₄) (a.here hq (by omega) h₉) h₁),
    parallel (a.side hp (by omega) h₅) (a.side hq (by omega) h₁₀)
      (rank_recover (a.here hp (by omega) h₅) (a.here hq (by omega) h₁₀) he h₂),
    parallel (a.side hp hi h₆) (a.side hq hj h₁₁)
      (rank_recover (a.here hp hi h₆) (a.here hq hj h₁₁) he' h₃)⟩

theorem unique_observer {a b c : ℂ} (ht : turn a b c ≠ 0)
    (h : Matches a b c a b c p q) : p = q := by
  obtain ⟨ha,hb,hc⟩ := h
  simp only [det,sub_re,sub_im] at ha hb hc
  apply Complex.ext
  · apply sub_eq_zero.mp
    apply mul_left_cancel₀ ht
    rw [mul_zero]
    simp only [turn,det,sub_re,sub_im]
    linear_combination (c.re-a.re)*(hb-ha)-(b.re-a.re)*(hc-ha)
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ ht
  rw [mul_zero]
  simp only [turn,det,sub_re,sub_im]
  linear_combination (c.im-a.im)*(hb-ha)-(b.im-a.im)*(hc-ha)

theorem row_card (hs : B ⊆ P) (hi : i+2 < S.card) (L : ℕ) :
    (a.row B L i).card = (B.filter fun p => a.Fits L p i).card := by
  apply card_image_of_injOn
  intro p hp q hq he
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  obtain ⟨hq,hq'⟩ := mem_filter.mp hq
  exact unique_observer (a.g.oriented _ _ _ (by omega) (by omega) hi).ne'
    (a.matched (hs hp) (hs hq) hi hi hp' hq' he)

theorem common (ha : A ⊆ P) (hb : B ⊆ P) (hi : i+2 < S.card) (hj : j+2 < S.card)
    (hn : det (a.g.edge i) (a.g.edge j) ≠ 0) (L : ℕ)
    (hc : ∀ r : Coeff, r ≠ 0 → eval (a.g.v i) r = 0 → (locus A r).card ≤ b) :
    (a.row A L i ∩ a.row B L j).card ≤ b := by
  let T := (A.filter fun p => a.Fits L p i).filter fun p => a.record L i p ∈ a.row B L j
  have hs : T ⊆ A := (filter_subset ..).trans (filter_subset ..)
  have hh : a.row A L i ∩ a.row B L j ⊆ T.image (a.record L i) := by
    intro t ht
    obtain ⟨ht,h⟩ := mem_inter.mp ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,h⟩,rfl⟩
  have h : OnConic (insert (a.g.v i) (insert (a.g.v (i+1)) (insert (a.g.v (i+2)) T))) := by
    apply through_three (a.g.oriented _ _ _ (by omega) (by omega) hi).ne' hn
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨y,hy,he⟩ := mem_image.mp hx'
    obtain ⟨hx,hf⟩ := mem_filter.mp hx
    obtain ⟨hy,hg⟩ := mem_filter.mp hy
    exact ⟨y,a.matched (ha hx) (hb hy) hi hj hf hg he.symm⟩
  obtain ⟨r,hr,he⟩ := on_conic.mp h
  have ht : T ⊆ locus A r := by
    intro p hp
    exact mem_filter.mpr ⟨hs hp,he p (mem_insert_of_mem (mem_insert_of_mem
      (mem_insert_of_mem hp)))⟩
  exact (card_le_card hh).trans (card_image_le.trans ((card_le_card ht).trans
    (hc r hr (he _ (mem_insert_self ..)))))

end Board

theorem Scene.common {R : Finset ℝ} (a : Scene S P R) (ha : A ⊆ P) (hb : B ⊆ P) (hi : i+2 < S.card) (hj : j+2 < S.card)
    (hn : det (a.g.edge i) (a.g.edge j) ≠ 0) (L : ℕ)
    (hc : ∀ r : Coeff, r ≠ 0 → eval (a.g.v i) r = 0 → (locus A r).card ≤ b) :
    (a.row A L i ∩ a.row B L j).card ≤ b :=
  a.toBoard.common ha hb hi hj hn L hc

end Views

end Directions
