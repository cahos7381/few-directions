module

public import Addenda.Counting.Corona28RunnerAdvance

/-!
# A reduced half-set with a uniquely represented square is rigid
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {U V X Y C D T S A B : Finset ℂ} {h q k r : ℕ} {a b c d g z x y : ℂ}

theorem narrow_gap (s : Solution X T) (f : Alone X b) (hs : Narrow T k) (hx : X.card=k)
    (hd : d∈layer (2*k) (b^2)) (hm : d∉T) :
    ∀ x∈X, (b^2/d)*x≠-b → (b^2/d)*x∈X := by
  have hk : 0<k := hx ▸ card_pos.mpr ⟨b,f.1⟩
  have hp : 0<2*k := by omega
  have hn := unit_ne (s.unit _ f.1)
  have hr := f.record s hk hx hs hd hm
  intro x hx' he
  have hv := unit_ne (s.unit _ hx')
  have hw := square_layer hp hn hd _ (s.into_layer hp hs f.1 hx')
  have hd' : d/x∉X := fun hy => hm
    (s.labels.subset (mem_mul.mpr ⟨_,hy,_,hx',div_mul_cancel₀ _ hv⟩))
  rw [div_mul_eq_mul_div,←div_div_eq_mul_div] at he ⊢
  by_contra hf
  have hh := (defect_bit (pow_ne_zero 2 hn) hw).mpr
    (show d/x∉X.erase b ∧ b^2/(d/x)∉X.erase b from
      ⟨fun h => hd' (mem_erase.mp h).2,fun h => hf (mem_erase.mp h).2⟩)
  rw [hr.left,mem_insert,mem_singleton] at hh
  rcases hh with h|h
  · exact hd' (by rw [h];exact f.1)
  exact he (by rw [h,div_neg_eq_neg_div,pow_two,mul_div_cancel_right₀ _ hn])

theorem narrow_order (s : Solution X T) (f : Alone X b) (hs : Narrow T k) (hx : X.card=k)
    (hr : Reduced X) (hd : d∈layer (2*k) (b^2)) (hm : d∉T) :
    orderOf (b^2/d)=2*k := by
  have hk : 0<k := hx ▸ card_pos.mpr ⟨b,f.1⟩
  have hp : 0<2*k := by omega
  have hn := unit_ne (s.unit _ f.1)
  have hn' := pow_ne_zero 2 hn
  have hd' := unit_ne (layer_unit hp (by rw [norm_pow,s.unit _ f.1,one_pow]) hd)
  let g := b^2/d
  have hg : g≠0 := div_ne_zero hn' hd'
  have hg' : g≠1 := by
    intro he
    have he' := (div_eq_one_iff_eq hd').mp he
    exact hm (by rw [←he',pow_two,←s.labels];exact mul_mem_mul f.1 f.1)
  have ht : g^(2*k)=1 := by
    rw [show g=b^2/d from rfl,div_pow,(mem_layer hp hn').mp hd,div_self (pow_ne_zero _ hn')]
  have hq := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one ht) hp
  have ho := advance_single s.unit hr hg hq hg' (neg_ne_zero.mpr hn)
    (narrow_gap s f hs hx hd hm) f.1
  have hu : insert d T⊆layer (orderOf g) (b^2) := by
    apply insert_subset
    · rw [mem_layer hq hn']
      have he := pow_orderOf_eq_one g
      rw [show g=b^2/d from rfl,div_pow,div_eq_one_iff_eq (pow_ne_zero _ hd')] at he
      exact he.symm
    intro z hz
    obtain ⟨x,hx',y,hy,rfl⟩ := mem_mul.mp (s.labels.symm.subset hz)
    rw [mem_layer hq hn',mul_pow,(mem_layer hq hn).mp (ho hx'),
      (mem_layer hq hn).mp (ho hy),pow_two, mul_pow]
  have hc := card_le_card hu
  rw [card_insert_of_notMem hm,card_layer hq hn'] at hc
  exact le_antisymm (orderOf_le_of_pow_eq_one hp ht) (by rw [←hx,s.width];exact hc)

theorem narrow_arc (s : Solution X T) (f : Alone X b) (hs : Narrow T k) (hx : X.card=k)
    (hd : d∈layer (2*k) (b^2)) (hm : d∉T) (hg : orderOf (b^2/d)=2*k) :
    X=shift b (arc (b^2/d) k) := by
  have hk : 0<k := hx ▸ card_pos.mpr ⟨b,f.1⟩
  have hn := unit_ne (s.unit _ f.1)
  have hd' := unit_ne (layer_unit (by omega : 0<2*k) (by rw [norm_pow,s.unit _ f.1,one_pow]) hd)
  refine advance_arc ?_ (div_ne_zero (pow_ne_zero 2 hn) hd') f.1 hn hx
    (narrow_gap s f hs hx hd hm)
  exact fun i hi hj => pow_ne_one_of_lt_orderOf hi.ne' (by rwa [hg])

theorem narrow_reduced (s : Solution X T) (f : Alone X b) (hs : Narrow T k) (hx : X.card=k)
    (hr : Reduced X) :
    ∃ d∈layer (2*k) (b^2), d∉T ∧ orderOf (b^2/d)=2*k ∧ X=shift b (arc (b^2/d) k) := by
  have hk : 0<k := hx ▸ card_pos.mpr ⟨b,f.1⟩
  have hn := unit_ne (s.unit _ f.1)
  have h : ¬layer (2*k) (b^2)⊆T := by
    intro h
    have hc := card_le_card h
    rw [card_layer (by omega) (pow_ne_zero _ hn)] at hc
    have := s.width
    omega
  obtain ⟨d,hd,hm⟩ := not_subset.mp h
  have hg := narrow_order s f hs hx hr hd hm
  exact ⟨d,hd,hm,hg,narrow_arc s f hs hx hd hm hg⟩

theorem narrow_unique (s : Solution X T) (f : Alone X b) (hs : Narrow T k) (hx : X.card=k)
    (hr : Reduced X) (t : Solution Y T) (g : Alone Y b) : Y=X := by
  obtain ⟨d,hd,hm,hg,he⟩ := narrow_reduced s f hs hx hr
  have hy : Y.card=k := by have := s.width;have := t.width;omega
  exact (narrow_arc t g hs hy hd hm hg).trans he.symm

theorem narrow_pinned {𝓑 : Finset (Finset ℂ)} (s : Solution X T) (f : Alone X b)
    (hs : Narrow T k) (hx : X.card=k) (hr : Reduced X)
    (hc : ∀ Y∈𝓑, Solution Y T ∧ Alone Y b) : 𝓑.card≤1 :=
  card_le_one.mpr (fun _ hY _ hZ =>
    (narrow_unique s f hs hx hr (hc _ hY).1 (hc _ hY).2).trans
      (narrow_unique s f hs hx hr (hc _ hZ).1 (hc _ hZ).2).symm)

end Directions.Corona
