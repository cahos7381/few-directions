/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Inactive.CGRankShell

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Selecting exact cardinalities from an orbit neighborhood. -/

namespace ComplexGap

namespace Rank

variable {S : Finset Chart} {G : Type*} [AddCommGroup G] {D E R : Finset G}
  {A B X Z : Finset ℂ} {n m k d b : ℕ}

def outputs (S : Finset Chart) (A : Finset ℂ) := S.biUnion fun z => A.image (act z)

theorem outputs_cut (hk : 2 ≤ k) (ha : k ≤ X.card)
    (h : ∀ z∈S, ∀ x∈X, act z x ∈ Z) :
    ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧ (outputs S A).card ≤ Z.card + S.card*2 := by
  let W : Finset ℂ := {0,1}
  have hw : W.card=2 := card_pair zero_ne_one
  obtain ⟨A,hA,hB,hC⟩ := exists_subsuperset_card_eq (subset_union_left (s₁:=W) (s₂:=X))
    (show W.card≤k by omega) (ha.trans (card_le_card subset_union_right))
  refine ⟨A,hA (by simp [W]),hA (by simp [W]),hC,?_⟩
  have hs : outputs S A ⊆ Z ∪ outputs S W := by
    intro z hz
    obtain ⟨g,hg,hz⟩ := mem_biUnion.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rcases mem_union.mp (hB hx) with hx|hx
    · exact mem_union_right _ (mem_biUnion.mpr ⟨g,hg,mem_image_of_mem _ hx⟩)
    exact mem_union_left _ (h g hg x hx)
  have hv : (outputs S W).card ≤ S.card*2 :=
    card_biUnion_le_card_mul _ _ _ (fun _ _ => card_image_le.trans hw.le)
  exact ((card_le_card hs).trans (card_union_le _ _)).trans (Nat.add_le_add_left hv _)

def Upper (S : Finset Chart) (d : ℕ) : Prop :=
  ∀ L : ℕ, ∃ C : ℕ, ∀ k : ℕ, 2 ≤ k →
    ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
      ((outputs S A).card+L-k)^d ≤ C*k^(d-1)

theorem upper (M : Model S D) (h : Frame D E) (hd : 0<E.card) : Upper S E.card := by
  obtain ⟨R,b,hr,_,hR⟩ := h.cells
  let c := M.labels.card * R.card * shellFactor E.card b
  intro L
  refine ⟨(c+(S.card*2+L))^E.card,?_⟩
  intro k hk
  let P (n : ℕ) := k ≤ (M.region R E n).card
  have h₀ : ¬P 0 := by unfold P;rw [M.region_empty R hd,card_empty];omega
  have hex : ∃ n, P n := by
    refine ⟨k,?_⟩
    exact le_trans (by omega : k ≤ 2*k)
      ((Nat.le_self_pow hd.ne' _).trans (M.region_lower hr h k))
  have hv : ∀ n, ¬P n → (2*n)^E.card ≤ k :=
    fun n hn => (M.region_lower hr h n).trans (le_of_not_ge hn)
  obtain ⟨n,hn,hp,hm,hk'⟩ := first_radius P (show 0<k by omega) h₀ hex hv
  obtain ⟨A,hA,hB,hC,hu⟩ := outputs_cut hk hp
    (fun z hz _ hx => M.region_cover hR hz hx)
  refine ⟨A,hA,hB,hC,?_⟩
  have ht : (M.region R E (n+b)).card ≤ k + c*n^(E.card-1) := by
    let X := M.region R E (n+b)
    let Y := M.region R E (n-1)
    have hb : (X \ Y).card ≤ c*n^(E.card-1) := M.region_boundary R E hn b
    have he := card_sdiff_add_card_inter X Y
    have hi : (X ∩ Y).card ≤ Y.card := card_le_card inter_subset_right
    change ¬ k≤Y.card at hm
    change X.card ≤ _
    omega
  have hs : (outputs S A).card + L - k ≤ (c+(S.card*2+L))*n^(E.card-1) := by
    rw [add_mul]
    have hw := Nat.le_mul_of_pos_right (S.card*2+L) (show 0<n^(E.card-1) by positivity)
    omega
  calc
    _ ≤ ((c+(S.card*2+L))*n^(E.card-1))^E.card := Nat.pow_le_pow_left hs _
    _ = (c+(S.card*2+L))^E.card*(n^E.card)^(E.card-1) := by
      rw [mul_pow,←pow_mul,←pow_mul,mul_comm (E.card-1)]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk' _)

end Rank

end ComplexGap

end Directions.Critical
