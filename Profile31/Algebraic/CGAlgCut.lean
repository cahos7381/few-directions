/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Algebraic.CGAlgLoss

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Prescribed cardinality with two protected baseline points. -/

namespace ComplexGap

namespace Algebraic

variable {S : Finset Chart} {T : Finset Point} {p : Point} {X Z : Finset ℂ} {n k M : ℕ}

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

def budget (s M L : ℕ) := M+s*(2*(1+M))+M*(s*2+L)

theorem budget_pos {s M L : ℕ} (h : 0<M) : 0<budget s M L := by
  unfold budget
  omega

namespace Block

variable (H : Block S n)

theorem padded (hr : ∀ z∈S,z.1≠0) (k : ℕ) :
    ∃ X : Finset ℂ, k≤X.card ∧ X.card≤k+H.size ∧
      n * (outputs S X \ X).card ≤ S.card*(2*X.card) := by
  obtain ⟨X,hx,hl⟩ := H.many hr (k/H.size+1)
  refine ⟨X,?_,?_,Easy.excess_union S (fun z => X.image (act z)) X hl⟩
  · rw [hx,mul_comm]
    exact (Nat.lt_mul_div_succ k H.size_pos).le
  rw [hx,Nat.succ_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self k _) _

theorem cut (hk : 2≤k) (hr : ∀ z∈S,z.1≠0) (hn : 0<n) (hs : n*H.size≤M*k) (L : ℕ) :
    ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
      n*((outputs S A).card+L-k) ≤ budget S.card M L*k := by
  obtain ⟨X,hx,hu,hl⟩ := H.padded hr k
  obtain ⟨A,hA,hB,hC,hY⟩ := outputs_cut hk hx (S:=S) (Z:=outputs S X)
    (fun z hz x hx => mem_biUnion.mpr ⟨z,hz,mem_image_of_mem _ hx⟩)
  refine ⟨A,hA,hB,hC,?_⟩
  let d := (outputs S X \ X).card
  have he : (outputs S X).card ≤ d+X.card := by
    have he' := card_sdiff_add_card_inter (outputs S X) X
    have hi : (outputs S X ∩ X).card ≤ X.card := card_le_card inter_subset_right
    unfold d
    omega
  have hn' : n≤M*k := (Nat.le_mul_of_pos_right _ H.size_pos).trans hs
  have hz : X.card ≤ (1+M)*k := by
    rw [add_mul,one_mul]
    exact hu.trans (Nat.add_le_add_left ((Nat.le_mul_of_pos_left H.size hn).trans hs) _)
  have hd : n*d ≤ S.card*(2*((1+M)*k)) :=
    hl.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hz))
  calc
    _ ≤ n*(H.size+d+(S.card*2+L)) := Nat.mul_le_mul_left _ (by omega)
    _ = n*H.size+n*d+n*(S.card*2+L) := by rw [mul_add,mul_add]
    _ ≤ M*k+S.card*(2*((1+M)*k))+M*k*(S.card*2+L) :=
      Nat.add_le_add (Nat.add_le_add hs hd) (Nat.mul_le_mul_right _ hn')
    _ = _ := by unfold budget;ring

theorem cut_scene (he : ∀ z∈T,z.2≠0) (hp : p.2≠0) (hs : S=T.image (chart p))
    (hk : 2≤k) (hn : 0<n) (hb : n*H.size≤M*k) :
    ∃ A : Finset ℂ, 0∈A ∧ 1∈A ∧ A.card=k ∧
      n*excess A T ≤ budget S.card M (T.card^2)*k := by
  subst S
  have hr : ∀ z∈T.image (chart p),z.1≠0 := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact div_ne_zero hp (he _ hy)
  obtain ⟨A,h₀,h₁,hA,hu⟩ := H.cut hk hr hn hb (T.card^2)
  have hv : (directions (scene A T)).card ≤
      (outputs (T.image (chart p)) A).card + T.card^2 + 1 := by
    apply (card_le_card (Inactive.cover A hp he)).trans
    apply (card_insert_le _ _).trans
    exact Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le (Inactive.internal T))) _
  refine ⟨A,h₀,h₁,hA,(Nat.mul_le_mul_left n ?_).trans hu⟩
  unfold excess
  omega

end Block

end Algebraic

end ComplexGap

end Directions.Critical
