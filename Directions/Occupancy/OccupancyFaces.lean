module

public import Directions.Occupancy.OccupancyProjection

/-!
# The two exposed faces force a loss of four units
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Occupancy

variable {P V S : Finset ℂ} {a b c x y z u d : ℂ}

def loss (P V : Finset ℂ) (d a : ℂ) : ℕ := 2 - cost P V d a

def topFace (V : Finset ℂ) (u : ℂ) := V.filter fun a => ∀ b∈V, det u b ≤ det u a

theorem mem_top : a ∈ topFace V u ↔ a ∈ V ∧ ∀ b∈V, det u b ≤ det u a := mem_filter

theorem top_pos (hg : General P) (hs : V ⊆ P) (hu : u ≠ 0) (ha : a ∈ topFace V u)
    (hp : 0 < cost P V (code u) a) :
    cost P V (code u) a = 1 ∧ ∃ x∈topFace V u, x ≠ a := by
  obtain ⟨hav,h⟩ := mem_top.mp ha
  obtain ⟨x,hx,he,hd,hc⟩ := isolate hg (hs hav) V hp
  have hh := top_line hav he hu hd h
  rw [weight,ite_eq_right he,ite_eq_left hh] at hc
  split at hc
  · rename_i hm
    exact ⟨hc,x,mem_top.mpr ⟨hm,fun b hb => by rw [level_eq hu he hd]; exact h b hb⟩,he⟩
  omega

theorem top_loss (hg : General P) (hs : V ⊆ P) (hn : V.Nonempty) (hu : u ≠ 0) :
    2 ≤ ∑ a ∈ topFace V u, loss P V (code u) a := by
  obtain ⟨a,ha,h⟩ := exists_max_image V (det u) hn
  have hm := mem_top.mpr ⟨ha,h⟩
  by_cases hp : 0 < cost P V (code u) a
  · obtain ⟨hc,x,hx,he⟩ := top_pos hg hs hu hm hp
    have hl : cost P V (code u) x ≤ 1 := by
      by_cases ht : 0 < cost P V (code u) x
      · exact (top_pos hg hs hu hx ht).1.le
      omega
    apply le_trans _ (sum_le_sum_of_subset (show ({x,a} : Finset ℂ) ⊆ topFace V u by
      exact insert_subset hx (singleton_subset_iff.mpr hm)))
    rw [sum_pair he]
    unfold loss
    omega
  apply le_trans _ (single_le_sum (f:=loss P V (code u)) (fun _ _ => Nat.zero_le _) hm)
  unfold loss
  omega

theorem separate (hg : General P) (hs : V ⊆ P) (hn : 3 ≤ V.card) (hu : u ≠ 0) :
    Disjoint (topFace V u) (topFace V (-u)) := by
  refine disjoint_left.mpr ?_
  intro a h₁ h₂
  have hf : ∀ b∈V, (-u.im) * b.re + u.re * b.im + (-det u a) = 0 := by
    intro b hb
    have ha := (mem_top.mp h₁).2 b hb
    have he := (mem_top.mp h₂).2 b hb
    simp only [det,neg_re,neg_im] at ha he ⊢
    linarith
  have h : -u.im ≠ 0 ∨ u.re ≠ 0 := by
    by_contra! h
    exact hu (Complex.ext h.2 (neg_eq_zero.mp h.1))
  have := (hg.mono hs).line_card h hf
  omega

theorem total_loss (hg : General P) (hs : V ⊆ P) (hn : 3 ≤ V.card) (hd : d ∈ codes P) :
    4 ≤ ∑ a∈V, loss P V d a := by
  obtain ⟨x,-,y,-,hne,rfl⟩ := mem_codes.mp hd
  have hu := sub_ne_zero.mpr hne
  have hv := card_pos.mp (show 0 < V.card by omega)
  have h := top_loss hg hs hv hu
  have h' := top_loss hg hs hv (neg_ne_zero.mpr hu)
  rw [code_neg] at h'
  apply le_trans _ (sum_le_sum_of_subset
    (show topFace V (x-y) ∪ topFace V (-(x-y)) ⊆ V from
      union_subset (filter_subset ..) (filter_subset ..)))
  rw [sum_union (separate hg hs hn hu)]
  exact Nat.add_le_add h h'

theorem upper (hg : General P) (hs : V ⊆ P) (hn : 3 ≤ V.card) (hd : d ∈ codes P) :
    ∑ a∈V, cost P V d a ≤ 2*(V.card-2) := by
  have h : (∑ a∈V, cost P V d a) + ∑ a∈V, loss P V d a = V.card*2 := by
    rw [← sum_add_distrib]
    apply sum_const_nat
    intro a ha
    exact Nat.add_sub_of_le (cost_le hg (hs ha) V d)
  have := total_loss hg hs hn hd
  omega

end Occupancy
end Directions
