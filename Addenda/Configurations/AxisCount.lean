module

public import Addenda.Configurations.AxisThird

/-!
# Counting non-split quadruples using a reference
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

namespace Frequency

variable {K : ℕ} {i j : ℂ × ℂ × Bool}

abbrev Route := (Σ _ : ℂ, Σ _ : ℂ, ℂ)

def paths (A Y : Finset ℂ) (K : ℕ) (v : ℂ) : Finset Route :=
  A.sigma fun x => (options K Y v x).sigma fun y => options K Y v x ∪ options K Y v y

theorem path_bound (hk : 0 < K) :
    (paths A Y K v).card ≤ A.card * (cap K Y.card * (2*cap K Y.card)) := by
  rw [paths,card_sigma,←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro x _
  rw [card_sigma]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (size hk Y v x))
  rw [←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro y _
  rw [two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add (size hk _ _ _) (size hk _ _ _))

def triple (f : Route) : Finset ℂ := {f.1,f.2.1,f.2.2}

theorem Ref.route (g : Ref h K (code u) Y v) (q : Pair O A u (-u)) (ha : 5 ≤ A.card)
    (hr : A ⊆ roots h) (he : X ∈ remainder A u) :
    ∃ f ∈ paths A Y K v, triple f ⊆ X ∧ (triple f).card = 3 := by
  obtain ⟨hs,hx,_⟩ := mem_rem.mp he
  obtain ⟨B,hb,hc⟩ := exists_subset_card_eq (show 2 ≤ X.card by omega)
  obtain ⟨x,h₁,y,h₂,h₃⟩ := g.connect q ha hr he hb hc
  obtain ⟨hy,hny⟩ := mem_sdiff.mp h₂
  have hd : x ≠ y := fun e => hny (e ▸ h₁)
  have ht : ({x,y} : Finset ℂ) ⊆ X := insert_subset (hb h₁) (singleton_subset_iff.mpr hy)
  obtain ⟨w,hw,z,hz,hz'⟩ := g.connect q ha hr he ht (by simp [hd])
  simp only [mem_insert,mem_singleton] at hw
  simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hz
  refine ⟨⟨x,y,z⟩,mem_sigma.mpr ⟨hs (hb h₁),mem_sigma.mpr ⟨h₃,?_⟩⟩,
    insert_subset (hb h₁) (insert_subset hy (singleton_subset_iff.mpr hz.1)),?_⟩
  · rcases hw with rfl|rfl
    · exact mem_union_left _ hz'
    · exact mem_union_right _ hz'
  simp [triple,hd,Ne.symm hz.2.1,Ne.symm hz.2.2]

theorem Ref.count (g : Ref h K (code u) Y v) (q : Pair O A u (-u)) (ha : 7 ≤ A.card)
    (hr : A ⊆ roots h) :
    (remainder A u).card ≤ A.card * (cap K Y.card * (2*cap K Y.card)) := by
  choose! f hf hs ht using fun X (hX : X ∈ remainder A u) => g.route q (by omega) hr hX
  refine (card_le_card_of_injOn f hf ?_).trans (path_bound g.kp)
  intro X hX Z hZ he
  change f X = f Z at he
  exact q.three ha hX hZ (hs _ hX) (he.symm ▸ hs _ hZ) (ht _ hX)

end Frequency

end Trace

end Directions
