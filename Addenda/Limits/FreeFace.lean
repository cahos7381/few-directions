module

public import Addenda.Limits.FreeProject

/-!
# Isolating the lowest terms in each of four coordinates
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Generic

open Atoms Frequency Tangencies
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}

theorem Chart.first (g : Chart m h p Y X r W L) (t : ℂ) : ∃ d, low L X t d := by
  obtain ⟨x,hx⟩ := g.tile.pos
  have ha : (marks X).Nonempty := ⟨(x,true),mem_marks.mpr hx⟩
  obtain ⟨i,hi,hm⟩ := exists_min_image (marks X) (fun i => L i t) ha
  exact ⟨_,hm,i,hi,rfl⟩

theorem Chart.begin_at (g : Chart m h p Y X r W L) (hv : 2 ≤ m) (hw : m ≤ 4) (ht : t ∈ Y) (hm : low L X t d') :
    (layer X L t d' true).Nonempty := by
  by_contra hn
  have hz := not_nonempty_iff_eq_empty.mp hn
  have hA : (layer X L t d' false).Nonempty := by
    obtain ⟨⟨x,_|_⟩,hx,he⟩ := hm.2
    · exact ⟨x,mem_filter.mpr ⟨mem_marks.mp hx,he⟩⟩
    exact (hn ⟨x,mem_filter.mpr ⟨mem_marks.mp hx,he⟩⟩).elim
  have h₁ := g.tile.side (filter_subset ..) hA false
  have h₂ := g.ind.nonzero hw g.ref.pos g.ref.sub (erase_subset t Y)
    (card_pos.mp (by rw [card_erase_of_mem ht,g.ind.size];omega))
  have hs : sound Y (fun _ => 1) := fun _ _ => one_ne_zero
  have he := g.project ht hs hm
  simp [contribution,coeffAt,hz,dot,h₂] at he
  exact h₁ he

theorem Setup.begins (g : Setup h p Y X r W L) (ht : t ∈ Y) (hm : low L X t d') :
    (layer X L t d' true).Nonempty := g.begin_at (by decide) (by decide) ht hm

theorem Chart.face_zero (g : Chart m h p Y X r W L) (ht : t ∈ Y) (hm : low L X t d')
    (hs : sound Y τ) (hτ : (∑ y ∈ Y.erase t, y*τ y) = 0) :
    ∑ x ∈ layer X L t d' true, (W x:ℂ)*x*dot Y τ (L (x,true)) = 0 := by
  have hn : ∏ y ∈ Y.erase t, y*τ y ≠ 0 := prod_ne_zero_iff.mpr fun y hy =>
    mul_ne_zero (sound_id g.ref.pos g.ref.sub y (mem_erase.mp hy).2) (hs y (mem_erase.mp hy).2)
  have he := g.project ht hs hm
  simpa [contribution,coeffAt,hτ,mon,hn] using he

def test (z y : ℂ) : ℂ := (if y=z then -2 else 1)/y

theorem sound_test (hn : sound Y id) (z : ℂ) : sound Y (test z) := by
  intro y hy
  exact div_ne_zero (by split <;> norm_num) (hn y hy)

theorem test_value (hy : y ≠ 0) (z : ℂ) : y*test z y = if y=z then -2 else 1 := by
  rw [test,mul_div_cancel₀ _ hy]

theorem test_zero (hc : Y.card=4) (hn : sound Y id) (ht : t ∈ Y) (hz : z ∈ Y.erase t) :
    ∑ y ∈ Y.erase t, y*test z y = 0 := by
  rw [←add_sum_erase _ _ hz,test_value (y:=z) (hn _ (mem_erase.mp hz).2),ite_eq_left rfl]
  have he (i) (hi : i ∈ (Y.erase t).erase z) : i*test z i = 1 := by
    rw [test_value (y:=i) (hn _ (mem_erase.mp (mem_erase.mp hi).2).2),
      ite_eq_right (mem_erase.mp hi).1]
  rw [sum_congr rfl he,sum_const,card_erase_of_mem hz,card_erase_of_mem ht,hc]
  norm_num

end Generic

end Trace

end Directions
