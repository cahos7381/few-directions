module

public import Addenda.Counting.Corona28ParityHyper

/-!
# Descent of character majority

If the character is trivial on the low-growth subgroup, lift a
strict majority from the quotient. Otherwise whole cosets are balanced,
and it is enough to recurse on the incomplete square.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona.Parity

open Phase Signed TwoAtom

variable {U H A B S T : Finset ℂˣ} {χ ψ : ℂˣ → ℂ} {f : ℂˣ →* ℂˣ} {u v x y : ℂˣ}

/-- The strong induction hypothesis on the size of the ambient group. -/
def Smaller (U : Finset ℂˣ) :=
  ∀ {V E : Finset ℂˣ} {ξ : ℂˣ→ℂ}, V.card<U.card →
  IsFiniteSubgroup V → E⊆V → 1∈E → (E*E).card<2*E.card →
  Odd (E*E).card → Tone V ξ → Majority ξ (E*E)

theorem quotient_smaller (hu : IsFiniteSubgroup U) (hs : H⊆U)
    (hf : QuotientBy H f) (hh : 2≤H.card) : (U.image f).card<U.card := by
  have hp := card_pos.mpr (hu.nonempty.image f)
  have hc := Nat.mul_le_mul_left (U.image f).card hh
  rw [←hf.exact_size hs hu] at hc
  omega

theorem Smaller.quotient (ih : Smaller U) (hu : IsFiniteSubgroup U) (ha : A⊆U)
    (h₁ : 1∈A) (hc : Tone U χ) (hs : H⊆U) (hf : QuotientBy H f) (hh : 2≤H.card)
    (ht : ∀ x∈H, χ x=1) (hd : (A*A*H).card < (A*A).card+H.card)
    (hm : (A.image f*A.image f).card<2*(A.image f).card)
    (ho : Odd (A.image f*A.image f).card) : Majority χ (A*A) := by
  obtain ⟨ψ,hψ,he⟩ := hc.descend hu hs hf ht
  apply lift_majority hu hs hf he (prod_sub hu ha ha) hd
  rw [image_mul]
  exact ih (quotient_smaller hu hs hf hh) (QuotientBy.image_group f hu)
    (image_mono _ ha) (by simpa using mem_image_of_mem f h₁) hm ho hψ

theorem Smaller.period (ih : Smaller U) (hu : IsFiniteSubgroup U) (ha : A⊆U)
    (h₁ : 1∈A) (hc : Tone U χ) (hm : (A*A).card<2*A.card) (ho : Odd (A*A).card)
    (hs : H⊆U) (hg : IsFiniteSubgroup H) (hh : 2≤H.card) (he : A*A*H=A*A) :
    Majority χ (A*A) := by
  let f : ℂˣ →* ℂˣ := powMonoidHom H.card
  have hf : QuotientBy H f := Phase.quotient hg
  have ht : ∀ x∈H, χ x=1 := by
    intro x hx
    by_contra hn
    have hb := hc.balanced (prod_sub hu ha ha) (hs hx) hn (fun y hy => by
      have hz := mul_mem_mul hy hx
      rw [he] at hz
      rwa [mul_comm x y])
    obtain ⟨k,hk⟩ := ho
    omega
  apply ih.quotient hu ha h₁ hc hs hf hh ht (by rw [he];omega)
  · apply Nat.lt_of_mul_lt_mul_right (a:=H.card)
    rw [←image_mul,←hf.size,he,Nat.mul_assoc,←hf.size]
    have := card_le_card (subset_mul_left A hg.one_mem)
    omega
  rw [←image_mul]
  exact (Nat.odd_mul.mp (show Odd (((A*A).image f).card*H.card) by rwa [←hf.size,he])).1

theorem Smaller.subcritical (ih : Smaller U) (hu : IsFiniteSubgroup U) (ha : A⊆U)
    (h₁ : 1∈A) (hc : Tone U χ) (hm : (A*A).card<2*A.card) (ho : Odd (A*A).card)
    (hl : (A*A).card+1≠2*A.card) : Majority χ (A*A) := by
  have hn : A.Nonempty := ⟨1,h₁⟩
  let H := (A*A).mulStabilizer
  have hg : IsFiniteSubgroup H := Phase.period_group (hn.mul hn)
  have he : A*A*H=A*A := mul_mulStabilizer_eq_self (hn.mul hn)
  have hs : H⊆U := by
    intro x hx
    have hz := mul_mem_mul (mul_mem_mul h₁ h₁) hx
    change 1*1*x∈A*A*H at hz
    rw [he,one_mul,one_mul] at hz
    exact prod_sub hu ha ha hz
  have hh : 2≤H.card := by
    have hk : (A*H).card+(A*H).card≤(A*A).card+H.card :=
      card_mul_stabilizer_add_le hn hn
    have := card_le_card (subset_mul_left A hg.one_mem)
    omega
  exact ih.period hu ha h₁ hc hm ho hs hg hh he

theorem Smaller.coset (ih : Smaller U) (hu : IsFiniteSubgroup U) (hs : H⊆U)
    (hg : IsFiniteSubgroup H) (hp : ¬U⊆H) (hc : Tone U χ)
    (hz : u∈U) (he : B⊆translate u H) (he' : u∈B)
    (hm : (B*B).card<2*B.card) (ho : Odd (B*B).card) : Majority χ (B*B) := by
  have ht : H.card<U.card := card_lt_card ⟨hs,hp⟩
  have hsub : B⊆U := he.trans ((translate_subset_mul hz).trans (prod_sub hu Subset.rfl hs))
  have hsmall : translate u⁻¹ B⊆H := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_translate_iff.mp hy
    exact mem_translate_inv.mp (he hx)
  have h1 : 1∈translate u⁻¹ B := by simpa using mem_translate (x:=u⁻¹) he'
  have hid : translate u⁻¹ B*translate u⁻¹ B=translate (u⁻¹*u⁻¹) (B*B) := by
    rw [←translate_mul,mul_translate,translate_trans]
  have hw := ih ht hg hsmall h1 (by rwa [hid,card_translate,card_translate])
    (by rwa [hid,card_translate]) (hc.mono hs)
  rw [hid] at hw
  exact (hc.shifted hu (hu.inv_mem hz) (prod_sub hu hsub hsub)).mp hw

theorem majority_union (hd : Disjoint S T)
    (hs : S.card=2*(plus χ S).card) (ht : Majority χ T) :
    Majority χ (S∪T) := by
  have hx : Disjoint (plus χ S) (plus χ T) := hd.mono (filter_subset ..) (filter_subset ..)
  have he : plus χ (S∪T) = plus χ S ∪ plus χ T := filter_union ..
  rw [Majority,card_union_of_disjoint hd,he,card_union_of_disjoint hx]
  unfold Majority at ht
  omega

theorem Smaller.hyper (ih : Smaller U) (hu : IsFiniteSubgroup U) (ha : A⊆U)
    (h₁ : 1∈A) (hc : Tone U χ) (hm : (A*A).card+1=2*A.card)
    (ho : Odd (A*A).card) (hh : Hyper U A H) (hh' : 2≤H.card) : Majority χ (A*A) := by
  let f : ℂˣ →* ℂˣ := powMonoidHom H.card
  have hf : QuotientBy H f := Phase.quotient hh.group
  by_cases ht : ∀ x∈H, χ x=1
  · have hq := hyper_count hh hf hm
    have hl := hf.loss hh
    have hs := hh.low
    apply ih.quotient hu ha h₁ hc hh.sub hf hh' ht (by omega) (by omega)
    exact ⟨(A.image f*A.image f).card/2,by omega⟩
  push Not at ht
  obtain ⟨z,hz,hz'⟩ := ht
  by_cases he : A*A*H⊆A*A
  · exact ih.period hu ha h₁ hc (by omega) ho hh.sub hh.group hh'
      (Subset.antisymm he (subset_mul_left _ hh.group.one_mem))
  obtain ⟨x,hx,hx'⟩ := not_subset.mp he
  obtain ⟨u,hu',htu,hxu⟩ := hf.sparse hh (mem_sdiff.mpr ⟨hx,hx'⟩)
  obtain ⟨he',hd⟩ := part_split hh hf hu' htu hx' hxu
  obtain ⟨hm',ho'⟩ := square_small hh hf hu' htu hx' hxu hm
  rw [he']
  apply majority_union hd
  · exact hc.balanced (sdiff_subset.trans (prod_sub hu (prod_sub hu ha ha) hh.sub))
      (hh.sub hz) hz' (fun _ hy => outside_stable hh.group hz hy)
  exact ih.coset hu hh.sub hh.group hh.proper hc (ha hu') inter_subset_right
    (mem_inter.mpr ⟨hu',self_mem_translate hh.group.one_mem⟩) hm' ho'

end Directions.Corona.Parity
