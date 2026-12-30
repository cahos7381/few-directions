module

public import Addenda.Counting.Corona28RunnerFringe
public import Addenda.Counting.Critical28Binary

/-!
# A single exceptional position forces a short orbit or a progression
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {U V X Y C D T S A B : Finset ℂ} {h q k r : ℕ} {a b c d g z x y : ℂ}


/-- Advancing by g stays in X, except possibly when the image is a.
The only incomplete orbit can be the one containing a. -/
theorem advance_cost (hu : UnitSet X) (hg : g≠0) (hp : 0<orderOf g)
    (ha : a≠0) (hs : ∀ x∈X, g*x≠a → g*x∈X) :
    (proj (orderOf g) X).card*orderOf g<X.card+orderOf g := by
  let h := orderOf g
  have he : g^h=1 := pow_orderOf_eq_one _
  have hd : Distinct g h := fun _ hi hj => pow_ne_one_of_lt_orderOf hi.ne' hj
  have hc : arc g h=roots h := by
    apply eq_of_subset_of_card_le _ (by rw [hd.card hg le_rfl,card_roots hp])
    intro y hy
    obtain ⟨j,-,rfl⟩ := mem_arc.mp hy
    exact power_root hp he _
  have ht : fill X h \ X ⊆ layer h a := by
    intro y hy
    obtain ⟨hf,hn⟩ := mem_sdiff.mp hy
    obtain ⟨x,hx,hxy⟩ := (in_fill hp).mp hf
    have hv := unit_ne (hu _ hx)
    have hr : y/x∈arc g h := by
      rw [hc,mem_roots hp,div_pow,←hxy,div_self (pow_ne_zero _ hv)]
    obtain ⟨j,-,hj⟩ := mem_arc.mp hr
    by_contra hm
    rw [mem_layer hp ha,←hxy] at hm
    have ht : ∀ i:ℕ,g^i*x∈X := by
      intro i
      induction i with
      | zero => simpa
      | succ i ih =>
        rw [pow_succ',mul_assoc]
        refine hs _ ih ?_
        intro hf
        apply hm
        rw [←hf,←mul_assoc,←pow_succ',mul_pow,←pow_mul,mul_comm (i+1),pow_mul,he,one_pow,one_mul]
    exact hn (by simpa [hj,div_mul_cancel₀ _ hv] using ht j)
  have ht' : fill X h \ X ⊂ layer h a := by
    refine ⟨ht,?_⟩
    intro ho
    have hz := mem_sdiff.mp (ho ((mem_layer hp ha).mpr rfl))
    obtain ⟨x,hx,he⟩ := (in_fill hp).mp hz.1
    exact (mem_sdiff.mp (ho ((mem_layer hp ha).mpr he))).2 hx
  have hl := card_lt_card ht'
  rw [card_layer hp ha] at hl
  have hq := card_sdiff_add_card_eq_card (fill_sub hp X)
  rw [fill_card hu hp] at hq
  change (proj h X).card*h < X.card+h
  change (fill X h \ X).card+X.card=(proj h X).card*h at hq
  omega

theorem advance_single (hu : UnitSet X) (hr : Reduced X) (hg : g≠0)
    (hp : 0<orderOf g) (hn : g≠1) (ha : a≠0)
    (hs : ∀ x∈X, g*x≠a → g*x∈X) (hb : b∈X) : X⊆layer (orderOf g) b := by
  have hc : (proj (orderOf g) X).card≤1 := by
    by_contra! he
    exact hn (orderOf_eq_one_iff.mp (hr _ ⟨hp,he,advance_cost hu hg hp ha hs⟩))
  intro x hx
  rw [mem_layer hp (unit_ne (hu _ hb))]
  exact card_le_one_iff.mp hc (in_proj.mpr ⟨x,hx,rfl⟩) (in_proj.mpr ⟨b,hb,rfl⟩)

theorem advance_arc (hd : Distinct g (2*k)) (hg : g≠0)
    (hb : b∈X) (hn : b≠0) (hc : X.card=k)
    (hs : ∀ x∈X, g*x≠-b → g*x∈X) : X=shift b (arc g k) := by
  symm
  apply eq_of_subset_of_card_le _ (by rw [shift_size hn,hd.card hg (by omega),hc])
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_shift.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_arc.mp hy
  clear hx hy
  induction j with
  | zero => simpa
  | succ i ih =>
    rw [pow_succ',mul_left_comm]
    refine hs _ (ih (by omega)) ?_
    intro he
    rw [mul_left_comm,←pow_succ'] at he
    have hf : g^(i+1)= -1 := mul_left_cancel₀ hn (he.trans (mul_neg_one _).symm)
    exact hd (i+1+(i+1)) (by omega) (by omega) (by rw [pow_add,hf,neg_mul_neg,one_mul])

end Directions.Corona
