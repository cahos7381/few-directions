module

public import Addenda.Counting.Corona28ParityMajority

/-!
# Resolving the half-step ambiguity of a critical cyclic square

Products inside a fixed even polygon determine which of its two square
roots can be used, except when a genuine symmetry exchanges the two.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase Signed TwoAtom Turn.Petals

variable {P Q D E S T : Finset ℂ} {h k : ℕ} {a b z x y : ℂ}

theorem roots_majority (hk : 0<k) (hs : E⊆roots (2*k))
    (hm : (E*E).card<2*E.card) :
    (E*E).card<2*((E*E).filter fun x=>x^k=1).card ∨
    ∃ x∈roots (2*k), x^k= -1 ∧ ∀ y∈E*E, x*y∈E*E := by
  have hh : 0<2*k := by omega
  have hu : UnitSet (roots (2*k)) := fun _ hz => roots_unit hh hz
  obtain ⟨U,hU⟩ := exists_lift hu
  obtain ⟨A,rfl⟩ := exists_lift (P:=E) (fun _ hz => hu _ (hs hz))
  have hg := group_roots hh hU
  have hA : A⊆U := fun _ hx => mem_coords.mp (hU.symm ▸ hs (mem_coords.mpr hx))
  let χ := fun x:ℂˣ => (x:ℂ)^k
  have hc : Parity.Tone U χ := by
    constructor
    · intro x _ y _
      unfold χ
      rw [Units.val_mul,mul_pow]
    intro x hx
    have hx' : (x:ℂ)∈roots (2*k) := hU ▸ mem_coords.mpr hx
    unfold χ
    rw [←pow_add,←two_mul]
    exact (mem_roots hh).mp hx'
  have hmul : coords A*coords A=coords (A*A) := (image_mul (Units.coeHom ℂ)).symm
  rw [hmul,card_coords,card_coords] at hm
  rw [hmul,card_coords]
  rcases Parity.majority_or_flip hg hA hm hc with hm|⟨u,hu,hu',he⟩
  · left
    rw [coords,filter_image,card_image_of_injective _ Units.val_injective]
    exact hm
  right
  refine ⟨(u:ℂ),hU ▸ mem_coords.mpr hu,hu',?_⟩
  intro y hy
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  exact mem_coords.mpr (he _ hv)

theorem divide_prod (E : Finset ℂ) (a : ℂ) :
    E.image (·/a) * E.image (·/a) = (E*E).image (·/(a*a)) := by
  ext z
  rw [mem_mul,mem_image]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    obtain ⟨x',hx',rfl⟩ := mem_image.mp hx
    obtain ⟨y',hy',rfl⟩ := mem_image.mp hy
    exact ⟨_,mul_mem_mul hx' hy',(div_mul_div_comm ..).symm⟩
  rintro ⟨z,hz,rfl⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
  exact ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,div_mul_div_comm ..⟩

theorem layer_majority (hk : 0<k) (ha : a≠0) (hs : E⊆layer (2*k) a)
    (hm : (E*E).card<2*E.card) :
    (E*E).card<2*((E*E).filter fun x=>x^k=(a*a)^k).card ∨
    ∃ x∈roots (2*k), x^k= -1 ∧ ∀ y∈E*E, x*y∈E*E := by
  have hh : 0<2*k := by omega
  have hsub : E.image (·/a) ⊆ roots (2*k) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [mem_roots hh,div_pow,(mem_layer hh ha).mp (hs hx),div_self (pow_ne_zero _ ha)]
  have h₂ := mul_ne_zero ha ha
  have hi : Function.Injective (fun x:ℂ => x/(a*a)) := fun _ _ he => (div_left_inj₀ h₂).mp he
  have hi' : Function.Injective (fun x:ℂ => x/a) := fun _ _ he => (div_left_inj₀ ha).mp he
  have hm' : (E.image (·/a)*E.image (·/a)).card<2*(E.image (·/a)).card := by
    rwa [divide_prod,card_image_of_injective _ hi,card_image_of_injective _ hi']
  have he := roots_majority hk hsub hm'
  rw [divide_prod,card_image_of_injective _ hi,filter_image,card_image_of_injective _ hi] at he
  rcases he with he|⟨x,hx,hx',ht⟩
  · left
    simpa only [div_pow,div_eq_iff (pow_ne_zero _ h₂),one_mul] using he
  right
  refine ⟨x,hx,hx',?_⟩
  intro y hy
  obtain ⟨z,hz,hz'⟩ := mem_image.mp (ht _ (mem_image_of_mem _ hy))
  have h : z=x*y := hi (by dsimp;rwa [mul_div_assoc])
  exact h ▸ hz

theorem both_signs (hk : 0<k) (ha : a≠0) (hb : b≠0)
    (hs : E⊆layer (2*k) a) (ht : T⊆layer (2*k) b) (he : E*E=T*T)
    (hm : (E*E).card<2*E.card) (hn : (T*T).card<2*T.card)
    (hx : a^(2*k)≠b^(2*k)) :
    ∃ x∈roots (2*k), x^k= -1 ∧ ∀ y∈E*E, x*y∈E*E := by
  rcases layer_majority hk ha hs hm with hE|hE
  · rcases layer_majority hk hb ht hn with hT|hT
    · rw [←he] at hT
      have hd : Disjoint ((E*E).filter fun x=>x^k=(a*a)^k)
          ((E*E).filter fun x=>x^k=(b*b)^k) := by
        rw [disjoint_left]
        intro z hz hz'
        have h := (mem_filter.mp hz).2.symm.trans (mem_filter.mp hz').2
        exact hx (by rw [pow_mul,pow_mul,pow_two a,pow_two b];exact h)
      have hc := card_le_card (union_subset (filter_subset (fun x=>x^k=(a*a)^k) (E*E))
        (filter_subset (fun x=>x^k=(b*b)^k) (E*E)))
      rw [card_union_of_disjoint hd] at hc
      omega
    rwa [he]
  exact hE

end Directions.Corona
