module

public import Addenda.Counting.Critical28Orbit

/-!
# Reduced critical squares on finite cyclic groups
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}


namespace Critical

variable {A B C U V E W : Finset ℂ} {q p j : ℕ}

variable {D J H : Finset ℂˣ}

theorem proj_coords (D : Finset ℂˣ) (h : ℕ) :
    proj h (coords D)=coords (D.image (powMonoidHom h : ℂˣ →* ℂˣ)) := by
  simp only [proj,coords,image_image,Function.comp_def,powMonoidHom_apply,Units.val_pow_eq_pow_val]

theorem expand (h₁ : 1∈D) (hr : Reduced (coords D)) (hg : TwoAtom.Generates J D) :
    TwoAtom.Expands J D := by
  intro H hs hh hm hn
  by_contra! he
  have hq := Phase.quotient hh
  have hc : 2≤(D.image (powMonoidHom H.card : ℂˣ →* ℂˣ)).card := by
    by_contra! hl
    apply hn
    apply hg _ hs hh
    intro x hx
    have hr' := card_le_one_iff.mp (Nat.le_of_lt_succ hl)
      (mem_image_of_mem (powMonoidHom H.card : ℂˣ →* ℂˣ) hx)
      (mem_image_of_mem (powMonoidHom H.card : ℂˣ →* ℂˣ) h₁)
    have ht := (hq.eq_iff ..).mp hr'
    obtain ⟨y,hy,hy'⟩ := mem_translate_iff.mp ht
    rwa [←hy',one_mul]
  rw [hq.size] at he
  have := hr H.card ⟨by omega,by rw [proj_coords,card_coords];exact hc,by
    rw [proj_coords,card_coords,card_coords];exact he⟩
  omega

theorem cyclic_run (hj : IsFiniteSubgroup J) (hd : D⊆J) (ho : 1∈D)
    (hr : Reduced (coords D)) (hg : TwoAtom.Generates J D)
    (hk : 2≤D.card) (hw : (D*D).card+1=2*D.card) (hl : 2*D.card<J.card) :
    LongRun (coords D) := by
  obtain ⟨v,hv,hg',u,hu,he⟩ := TwoAtom.interval hj hd ho
    ⟨hk,hd,by omega⟩ (by omega) (expand ho hr hg)
  have hp := card_pos.mpr hj.nonempty
  have ha : UnitSet (coords J) := by rw [hj.coords_eq_roots];exact fun _ hx => roots_unit hp hx
  refine ⟨u,v,ha _ (mem_coords.mpr (hd hu)),ha _ (mem_coords.mpr hv),?_,?_⟩
  · rw [card_coords]
    intro i hi hi' hh
    have he' : v^i=v^0 := Units.ext (by simpa using hh)
    have := TwoAtom.power_injective hj hv hg' (mem_range.mpr (show i<J.card by omega))
      (mem_range.mpr hp) he'
    omega
  rw [card_coords]
  ext x
  rw [mem_shift]
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (he.symm.subset hy)
    exact ⟨_,mem_arc.mpr ⟨i,mem_range.mp hi,rfl⟩,by simp [mul_comm]⟩
  rintro ⟨y,hy,rfl⟩
  obtain ⟨i,hi,rfl⟩ := mem_arc.mp hy
  have ha' := mem_coords.mpr (he.subset (mem_image_of_mem _ (mem_range.mpr hi)))
  simpa [mul_comm] using ha'

theorem finite_run (ha : Solution A T) (hr : Reduced A) (hk : 2≤A.card)
    (hi : 1∈A) (hs : ∃ q:ℕ, 0<q ∧ A⊆roots q) :
    LongRun A ∨ ∃ q, 0<q ∧ q≤2*A.card ∧ T/T⊆roots q := by
  let q := Nat.find hs
  have hq : 0<q ∧ A⊆roots q := Nat.find_spec hs
  by_cases hm : q≤2*A.card
  · right
    refine ⟨q,hq.1,hm,?_⟩
    have ht : T⊆roots q := by
      rw [←ha.labels]
      intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
      exact mul_mem_roots hq.1 (hq.2 hx) (hq.2 hy)
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp hz
    exact div_root hq.1 (ht hx) (ht hy)
  obtain ⟨J,hJ⟩ := exists_lift (show UnitSet (roots q) from fun _ hx => roots_unit hq.1 hx)
  have hj := Phase.group_roots hq.1 hJ
  have hj' : J.card=q := by rw [←card_coords,hJ,card_roots hq.1]
  obtain ⟨D,hd⟩ := exists_lift ha.unit
  have hy : D⊆J := by
    intro x hx
    rw [←mem_coords,hJ]
    exact hq.2 (hd.subset (mem_coords.mpr hx))
  have hg : TwoAtom.Generates J D := by
    intro H hH hh hsub
    have hh' : A⊆roots H.card := by
      rw [←hd,←hh.coords_eq_roots]
      exact image_mono _ hsub
    have hx : q≤H.card := Nat.find_min' hs ⟨card_pos.mpr hh.nonempty,hh'⟩
    exact (eq_of_subset_of_card_le hH (by omega)).symm.subset
  have hw : (D*D).card+1=2*D.card := by
    rw [←card_coords (D*D),show coords (D*D)=coords D*coords D from
        image_mul (Units.coeHom ℂ) (s:=D) (t:=D),hd,ha.labels,←ha.width,←hd,card_coords]
  have hc : D.card=A.card := by rw [←card_coords,hd]
  left
  rw [←hd] at hr hi ⊢
  exact cyclic_run hj hy (mem_coords.mp hi) hr hg (by omega) hw (by omega)

end Critical

end Bands
end Directions
