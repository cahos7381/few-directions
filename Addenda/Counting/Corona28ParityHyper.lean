module

public import Addenda.Counting.Corona28ParityBase

/-!
# The one incomplete coset in a critical product

A maximal low-growth subgroup H leaves fewer than |H| missing points.
At most one H-coset in the completed product can have a gap. In that
case its entire intersection with the product is a local square.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona.Parity

open Phase Signed TwoAtom

variable {U H A B S T : Finset ℂˣ} {χ ψ : ℂˣ → ℂ} {f : ℂˣ →* ℂˣ} {u v x y : ℂˣ}

theorem hyper_of_not_expands (he : ¬Expands U A) :
    ∃ H, Hyper U A H ∧ 2≤H.card := by
  classical
  unfold Expands at he
  push Not at he
  obtain ⟨D,hd,hg,hc,hp,hl⟩ := he
  let V := U.powerset.filter (Candidate U A)
  have hD : D∈V := mem_filter.mpr ⟨mem_powerset.mpr hd,⟨hg,hd,hp,hl⟩⟩
  obtain ⟨H,hh,hm⟩ := exists_max_image V Finset.card ⟨D,hD⟩
  exact ⟨H,⟨(mem_filter.mp hh).2, fun E hE => hm E (mem_filter.mpr
      ⟨mem_powerset.mpr hE.sub,hE⟩)⟩,hc.trans (hm D hD)⟩

theorem group_translate (hg : IsFiniteSubgroup H) (ht : x∈H)
    (hy : y∈translate u H) : x*y∈translate u H := by
  obtain ⟨v,hv,rfl⟩ := mem_translate_iff.mp hy
  rw [mul_left_comm]
  exact mem_translate (hg.mul_mem ht hv)

theorem outside_stable (hg : IsFiniteSubgroup H) (ht : x∈H)
    (hy : y∈ (S*H) \ translate u H) : x*y∈ (S*H) \ translate u H := by
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  refine mem_sdiff.mpr ⟨?_,?_⟩
  · rw [mul_comm x y]
    have hc := mul_mem_mul hy ht
    rwa [mul_assoc,hg.mul_self] at hc
  intro he
  have hc := group_translate hg (hg.inv_mem ht) he
  exact hn (by simpa using hc)

theorem coset_subset (_hg : IsFiniteSubgroup H) (hu : u∈A) :
    translate (u*u) H ⊆ A*A*H :=
  translate_subset_mul (mul_mem_mul hu hu)

theorem hyper_small (hh : Hyper U A H) (hf : QuotientBy H f)
    (hm : (A*A).card<2*A.card) :
    (A.image f*A.image f).card<2*(A.image f).card := by
  have := hf.loss hh
  have := card_le_card (subset_mul_left A hh.group.one_mem)
  apply Nat.lt_of_mul_lt_mul_right (a:=H.card)
  rw [←image_mul,←hf.size,Nat.mul_assoc,←hf.size]
  omega

theorem hyper_count (hh : Hyper U A H) (hf : QuotientBy H f)
    (hm : (A*A).card+1=2*A.card) :
    (A.image f*A.image f).card+1=2*(A.image f).card := by
  have hl := hyper_small hh hf (by omega)
  apply le_antisymm hl
  by_contra! hn
  have hx := Nat.mul_le_mul_right H.card (Nat.succ_le_of_lt hn)
  rw [Nat.succ_mul,Nat.succ_mul,←image_mul,←hf.size,Nat.mul_assoc,←hf.size] at hx
  have hw := hh.low
  have hs := card_le_card (subset_mul_left (A*A) hh.group.one_mem)
  omega

theorem hyper_balance (hh : Hyper U A H) (hf : QuotientBy H f)
    (hm : (A*A).card+1=2*A.card) :
    (A*A*H).card+H.card=2*(A*H).card := by
  have he := congrArg (· * H.card) (hyper_count hh hf hm)
  rwa [Nat.add_mul, one_mul, mul_assoc, ←image_mul, ←hf.size, ←hf.size] at he

theorem unique_thin (hh : Hyper U A H) (hf : QuotientBy H f)
    (hu : u∈A) (hv : v∈A) (htu : Thin A H u) (htv : Thin A H v) :
    f u=f v := by
  by_contra hn
  have := hf.pair_size hu hv hn
  have := hh.low
  unfold Thin at *
  omega

theorem part_square (hh : Hyper U A H) (hf : QuotientBy H f)
    (hu : u∈A) (htu : Thin A H u) (hx : x∉A*A) (hx' : f x=f (u*u)) :
    (A*A) ∩ translate (u*u) H = part A H u * part A H u := by
  apply Subset.antisymm
  · intro z hz
    obtain ⟨hz,hz'⟩ := mem_inter.mp hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hz
    have he : f x=f (a*b) := hx'.trans ((hf.eq_iff ..).mpr hz').symm
    have hlow := sparse_pair (A:=A) hf.group ((hf.eq_iff ..).mp he) hx
    have hab : f a=f b := by
      by_contra hn
      have := hf.pair_size ha hb hn
      have := hh.low
      omega
    rw [hf.same (A:=A) hab] at hlow
    have hb' := unique_thin hh hf hb hu (by unfold Thin;omega) htu
    exact mul_mem_mul (mem_inter.mpr ⟨ha,(hf.eq_iff ..).mp (hab.trans hb')⟩)
      (mem_inter.mpr ⟨hb,(hf.eq_iff ..).mp hb'⟩)
  refine subset_inter (mul_subset_mul part_sub part_sub) ?_
  rw [←hh.group.mul_coset]
  exact mul_subset_mul inter_subset_right inter_subset_right

theorem part_split (hh : Hyper U A H) (hf : QuotientBy H f)
    (hu : u∈A) (htu : Thin A H u) (hx : x∉A*A) (hx' : f x=f (u*u)) :
    A*A = ((A*A*H) \ translate (u*u) H) ∪ (part A H u * part A H u) ∧
      Disjoint ((A*A*H) \ translate (u*u) H) (part A H u * part A H u) := by
  rw [←part_square hh hf hu htu hx hx']
  refine ⟨?_,sdiff_disjoint.mono_right inter_subset_right⟩
  ext z
  rw [mem_union,mem_sdiff,mem_inter]
  have hs : z∈A*A → z∈A*A*H := fun hz => subset_mul_left _ hh.group.one_mem hz
  have ht : z∈A*A*H → z∉A*A → z∈translate (u*u) H :=
    fun hz hn => hf.missing_sub hh hu htu (mem_sdiff.mpr ⟨hz,hn⟩)
  tauto

theorem square_small (hh : Hyper U A H) (hf : QuotientBy H f)
    (hu : u∈A) (htu : Thin A H u) (hx : x∉A*A) (hx' : f x=f (u*u))
    (hm : (A*A).card+1=2*A.card) :
    (part A H u * part A H u).card<2*(part A H u).card ∧
    Odd (part A H u * part A H u).card := by
  obtain ⟨he,hd⟩ := part_split hh hf hu htu hx hx'
  have h₀ := hyper_balance hh hf hm
  have h₁ := single_size hh.group hu
  have h₂ := card_sdiff_add_card_eq_card (coset_subset hh.group hu)
  rw [card_translate] at h₂
  rw [he,card_union_of_disjoint hd] at hm
  exact ⟨by omega,⟨(part A H u * part A H u).card/2,by omega⟩⟩

end Directions.Corona.Parity
