module

public import Directions.NearMinimum.DuoProducts

/-!
# Estimating cross directions supplied by each exception
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open LinearBound Third

variable {A B P Q I E T : Finset ℂ} {a z D n : ℕ} {p : ℂ} {f : ℂ → Prop}

theorem part (ha : A ⊆ P) (hb : B ⊆ Q) : crossCodes A B ⊆ crossCodes P Q := by
  intro d hd
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_cross.mp hd
  exact mem_cross.mpr ⟨_,ha hx,_,hb hy,hne,rfl⟩

theorem to_codes (A B : Finset ℂ) : crossCodes A B ⊆ codes (A ∪ B) := by
  intro d hd
  obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_cross.mp hd
  exact code_sub_mem (mem_union_left _ hx) (mem_union_right _ hy) hne

def opposite (P A B : Finset ℂ) (p : ℂ) := if p ∈ P then B else A

theorem available (ha : A ⊆ P) (hb : B ⊆ Q) (hp : p ∈ (P ∪ Q) \ (A ∪ B)) :
    (opposite P A B p).image (fan p) ⊆ crossCodes P Q := by
  intro d hd
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  have hsub : opposite P A B p ⊆ A ∪ B := by
    unfold opposite
    split
    · exact subset_union_right
    exact subset_union_left
  have hne : x ≠ p := fun h => hn (h ▸ hsub hx)
  unfold opposite at hx
  split at hx
  · rename_i ht
    exact mem_cross.mpr ⟨_,ht,_,hb hx,hne.symm,code_sub_swap ..⟩
  rename_i ht
  exact mem_cross.mpr ⟨_,ha hx,_,(mem_union.mp hp).resolve_left ht,hne,rfl⟩

structure Core (P Q A B : Finset ℂ) (D : ℕ) : Prop where
  left : A ⊆ P
  right : B ⊆ Q
  general : General (A ∪ B)
  chords : ∀ p ∈ ((P ∪ Q) \ (A ∪ B)).erase 0,
    8*D*(old (A ∪ B) p).card ≤ (crossCodes A B).card
  pairs : ∀ p ∈ ((P ∪ Q) \ (A ∪ B)).erase 0, ∀ q ∈ ((P ∪ Q) \ (A ∪ B)).erase 0,
    p^2 ≠ q^2 → 8*D^2*(shared (A ∪ B) p q).card ≤ (crossCodes A B).card

theorem supply (hd : 2 ≤ D) (hn : 9000000*(8*D^2)^7 ≤ n)
    (hm : (crossCodes P Q).card ≤ D*n)
    (ha : A ⊆ P) (hb : B ⊆ Q) (ha' : 2*n ≤ 3*A.card) (hb' : 2*n ≤ 3*B.card)
    (hf : Standard f) (hu : ∀ x ∈ A ∪ B, f x)
    (ho : ∀ p ∈ (P ∪ Q) \ (A ∪ B), ¬f p) : Core P Q A B D := by
  let K := 8*D^2
  have h₀ : 2 ≤ K := by unfold K;nlinarith
  have ht := Nat.one_le_pow 7 K (by omega)
  have hN : 9000000*K^7 ≤ n := hn
  have hl := (card_le_card (part ha hb)).trans hm
  have hz := bound hf hu hd (by omega) ha' hb' hl
  have hg := hf.general hu
  have hw : Size K (A ∪ B).card (codes (A ∪ B)).card := by
    have h₁ : 2*n ≤ 3*(A ∪ B).card :=
      ha'.trans (Nat.mul_le_mul_left _ (card_le_card subset_union_left))
    refine ⟨h₀,by omega,?_,?_⟩
    · have hx := lower (A := A ∪ B) (B := A ∪ B)
        (by rwa [union_self]) (card_pos.mp (by omega))
      have hy := card_le_card (to_codes (A ∪ B) (A ∪ B))
      rw [union_self] at hy
      omega
    exact (le_trans hz (Nat.mul_le_mul_left _ hl)).trans (by
      unfold K
      linarith only [Nat.mul_le_mul_left (D^2) h₁,Nat.zero_le (D^2*(A ∪ B).card)])
  have hi := hf.intersections hw hu ho
  refine ⟨ha,hb,hg,?_,?_⟩
  · intro p hp
    have h := (hi.chord _ hp).trans hz
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 8*D)
    unfold K at h
    linarith only [h]
  intro p hp q hq hne
  have h := (hi.double _ hp _ hq hne).trans hz
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 8*D)
  unfold K at h
  have hh : 8*D^2 ≤ (8*D^2)^2/D := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    rw [pow_two (8*D^2)]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  have hh' := (Nat.le_div_iff_mul_le (by omega : 0 < D)).mp hh
  linarith only [h,Nat.mul_le_mul_right (8*(shared (A ∪ B) p q).card) hh',
    Nat.zero_le (D^3*(shared (A ∪ B) p q).card)]


theorem Core.gain (h : Core P Q A B D) (hd : 0 < D)
    (hi : I ⊆ ((P ∪ Q) \ (A ∪ B)).erase 0) (hu : Set.InjOn symmetry ↑I)
    (hc : I.card ≤ 2*D) :
    (crossCodes A B).card + 4*I.card*min A.card B.card ≤ 4*(crossCodes P Q).card := by
  let F := fun p => (opposite P A B p).image (fan p)
  let z := (crossCodes A B).card
  have hs (p) : opposite P A B p ⊆ A ∪ B := by
    unfold opposite
    split
    · exact subset_union_right
    exact subset_union_left
  have hf (p) : F p ⊆ (A ∪ B).image (fan p) := image_mono _ (hs p)
  have ht (p) (hp : p ∈ I) : (old (A ∪ B) p).card ≤ z/(8*D) := by
    rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
    exact h.chords p (hi hp)
  have ha (p) (hp : p ∈ I) : min A.card B.card ≤ (F p).card+z/(8*D) := by
    have hn : p ∉ opposite P A B p := fun hh =>
      (mem_sdiff.mp (mem_erase.mp (hi hp)).2).2 (hs _ hh)
    have hm : min A.card B.card ≤ (opposite P A B p).card := by
      unfold opposite
      split <;> omega
    apply (hm.trans (fan_loss (h.general.mono (hs _)) hn)).trans
    exact Nat.add_le_add (le_refl _) ((card_le_card (inter_subset_inter (hf p)
      (codes_mono (hs p)))).trans (ht p hp))
  have hz (p) (hp : p ∈ I) : (F p ∩ crossCodes A B).card ≤ z/(8*D) :=
    (card_le_card (inter_subset_inter (hf _) (to_codes ..))).trans (ht p hp)
  have hr (p) (hp : p ∈ I) (q) (hq : q ∈ I) (hn : p ≠ q) :
      (F p ∩ F q).card ≤ z/(8*D^2) := by
    refine (card_le_card (inter_subset_inter (hf p) (hf q))).trans ?_
    rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
    exact h.pairs p (hi hp) q (hi hq) (fun he => hn (hu hp hq he))
  have hsub : crossCodes A B ∪ I.biUnion F ⊆ crossCodes P Q := by
    refine union_subset (part h.left h.right) ?_
    intro d hh
    obtain ⟨p,hp,hh⟩ := mem_biUnion.mp hh
    exact available h.left h.right (mem_erase.mp (hi hp)).2 hh
  have h₁ := union_bound _ _ ha hz hr
  have h₂ := scaled_loss (z := z) hc
  unfold z at h₁ h₂
  linarith only [h₁,h₂,card_le_card hsub]


theorem Core.orbits (h : Core P Q A B D) (hd : 2 ≤ D) (hn : 100*D^2 ≤ n)
    (hp : P.card = n) (hq : Q.card = n)
    (ha : A = P ∩ (A ∪ B)) (hb : B = Q ∩ (A ∪ B))
    (ha' : 2*n ≤ 3*A.card) (hb' : 2*n ≤ 3*B.card) (hm : (crossCodes P Q).card ≤ D*n) :
    ((((P ∪ Q) \ (A ∪ B)).erase 0).image symmetry).card < D := by
  let E := (P ∪ Q) \ (A ∪ B)
  let T := E.erase 0
  have hl : 2*n ≤ 3*min A.card B.card := by omega
  have h₀ := Nat.one_le_pow 2 D (by omega)
  have hz := lower h.general (show B.Nonempty from card_pos.mp (by omega))
  have h₁ : (T.image symmetry).card < 2*D := by
    by_contra! hh
    obtain ⟨I,hi,hu,hc⟩ := representatives T hh
    have hh' := h.gain (by omega) hi hu hc.le
    rw [hc] at hh'
    linarith only [hh',hm,Nat.mul_le_mul_left D hl,hz,ha',hn,h₀,
      Nat.zero_le (D*min A.card B.card)]
  by_contra! hh
  obtain ⟨I,hi,hu,hc⟩ := representatives T hh
  have hh' := h.gain (by omega) hi hu (by omega)
  rw [hc] at hh'
  have ht := pairs_card T
  have ht' : E.card ≤ T.card+1 := by unfold T;rw [card_erase_eq_ite];split <;> omega
  have hp' : P.card ≤ E.card+A.card := by
    have hx := card_le_card (sdiff_subset_sdiff (show P ⊆ P ∪ Q from subset_union_left)
      (Subset.refl (A ∪ B)))
    have hy := card_sdiff_add_card_inter P (A ∪ B)
    rw [←ha] at hy
    unfold E
    omega
  have hq' : Q.card ≤ E.card+B.card := by
    have hx := card_le_card (sdiff_subset_sdiff (show Q ⊆ P ∪ Q from subset_union_right)
      (Subset.refl (A ∪ B)))
    have hy := card_sdiff_add_card_inter Q (A ∪ B)
    rw [←hb] at hy
    unfold E
    omega
  have he : n ≤ min A.card B.card + 4*D := by omega
  linarith only [hh',hm,Nat.mul_le_mul_left D he,hz,ha',hn,h₀]

end Duo

end Directions
