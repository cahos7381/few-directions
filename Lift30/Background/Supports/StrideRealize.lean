module

public import Lift30.Background.Supports.StrideCost

/-!
# Every allowed length of the prescribed run occurs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Run

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}

theorem in_layers (ht : t≤k) (hh : 0<h) : arc g t⊆layers g h k := by
  intro z hz
  obtain ⟨j,hj,rfl⟩ := mem_arc.mp hz
  exact mem_layers.mpr ⟨j,hj.trans_le ht,_,one_mem_roots hh,mul_one _⟩

theorem full_run (hk : 2≤k) (ht : t≤k) (hh : 0<h)
    (hm : m=(2*k-1)*h) (hl : m+4≤2*n) (hb : 2*n≤m+h)
    (hg : IsPrimitiveRoot g N) (hd : h∣N) (hp : m<N) : Has g N n m t := by
  have hc : m+h=2*(k*h) := by
    rw [hm,Nat.sub_mul,one_mul,Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega)),mul_assoc]
  have hf : Counts n m h k (k*h-n) := ⟨hh,hk,by omega,hm,by omega⟩
  have hx := order_step hf hp hd hg
  have hn : 0<N := by omega
  have hu := roots_unit hn ((mem_roots hn).mpr hg.pow_eq_one)
  have hy := layers_size hh (unit_ne hu) hx (show k≤2*k by omega)
  have hw : k≤n := by
    have hv := Nat.mul_le_mul_left k (show 2≤h by omega)
    have hv' := Nat.le_mul_of_pos_left h (by omega : 0<k)
    have hw' := Nat.mul_le_mul_right h (show k≤2*k-1 by omega)
    omega
  obtain ⟨S,ha,hs,hn'⟩ := exists_subsuperset_card_eq (in_layers (g:=g) ht hh)
    ((arc_card_le g t).trans (ht.trans hw)) (by omega)
  have f : Sample S g h k (k*h-n) := ⟨hu,hx,hk,by omega,hs,by omega⟩
  exact ⟨S,hs.trans (layers_sub hh hn hd hg.pow_eq_one),ha,hn',by rw [card_lines,f.count,hm]⟩

theorem paired_run (hn : 5≤n) (ht : t≤k) (hm : m+4=2*n) (hk : m+2=(2*k-1)*2)
    (hN : m+2<N) (hg : IsPrimitiveRoot g N) (hd : 2∣N) : Has g N n m t := by
  obtain ⟨j,rfl⟩ := hd
  have hs : arc g t⊆arc g k := image_mono _ (range_mono ht)
  refine ⟨pairedArc g k,Turn.paired_unit hg (by omega) _,hs.trans subset_union_left,
    by rw [Turn.paired_size hg (by omega)];omega,?_⟩
  rw [card_lines,Turn.paired_count hg (by omega) (by omega)]
  omega

theorem cut_run (hk : 2≤k) (ht : t≤k) (hh : 0<h)
    (hm : m+4=2*n) (hl : m+2=(2*k-1)*h) (he : Even h)
    (ho : ∃ d, 1<d ∧ Odd d ∧ d∣h)
    (hg : IsPrimitiveRoot g N) (hd : h∣N) (hp : m+2<N) : Has g N n m t := by
  obtain ⟨S,δ,f⟩ := cut_exists hh he ho
  have hx := short_step hh hg (show (2*k-1)*h≤N by omega)
  have hN : 0<N := by omega
  have hu := roots_unit hN ((mem_roots hN).mpr hg.pow_eq_one)
  have hk' : 0<k := by omega
  refine ⟨Critical.extend S g h k,(extend_sub f.sub hk').trans (layers_sub hh hN hd hg.pow_eq_one),
    ?_,?_,?_⟩
  · intro z hz
    have hw := in_layers ht hh hz
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp hz
    rcases Nat.eq_zero_or_pos i with rfl|hip
    · rw [pow_zero];exact mem_union_left _ f.one
    refine mem_union_right _ (mem_sdiff.mpr ⟨hw,fun h => hx i hip (by omega) ?_⟩)
    rw [←pow_mul,mul_comm,pow_mul,(mem_roots hh).mp h]
  · have := extend_size f hk' hh (unit_ne hu) hx
    omega
  have hv : ({1,δ} : Finset ℂ)⊆layers g h (2*k-1) := by
    refine (insert_subset_iff.mpr ⟨one_mem_roots hh,singleton_subset_iff.mpr f.second⟩ :
      ({1,δ} : Finset ℂ)⊆roots h).trans (layers_roots (by omega))
  rw [card_lines,←prod_card,extend_labels f hk' hh hu hx,card_sdiff_of_subset hv,
    card_pair f.ne.symm,layers_size hh (unit_ne hu) hx le_rfl]
  omega

theorem low_iff (hn : 5≤n) (ht : 2≤t) (hm : m+4≤2*n) (hN : m+2<N)
    (hg : IsPrimitiveRoot g N) :
    Has g N n m t ↔ FitsLow n m t N := by
  refine ⟨low_needed ht hm hN hg,?_⟩
  rintro ⟨h,k,hh,hk,hd,⟨he,hb⟩|⟨he,hl,hv,rfl|ho⟩⟩
  · exact full_run (ht.trans hk) hk hh he hm hb hg hd (by omega)
  · exact paired_run hn hk he hl hN hg hd
  exact cut_run (ht.trans hk) hk hh he hl hv ho hg hd hN

end Turn.Run

end Directions
