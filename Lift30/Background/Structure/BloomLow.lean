module

public import Lift30.Background.Structure.BloomHigh

/-!
# Moving complete layers and moving a single exceptional layer
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Moduli

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Cardinal
variable {P Q S V R A B : Finset ℂ} {F L : PlaneMap}
  {x y z p q g α β : ℂ} {i j k l h n m N r : ℕ}

theorem dense (hn : 5≤n) (hm : m+4≤2*n) (f : Counts n m h k r) : Family n m := by
  obtain ⟨hh,hk,hr,he,hc⟩ := f
  refine ⟨∅,?_⟩
  intro g hg _
  have hd := hg.sep hh (2*k)
  have hl : ({1,g} : Finset ℂ)⊆layers g h k :=
    insert_subset_iff.mpr ⟨layers_roots (by omega) (one_mem_roots hh),
      singleton_subset_iff.mpr (layers_gen hk hh)⟩
  have hi := layers_size hh (unit_ne hg.1) hd (show k≤2*k by omega)
  obtain ⟨S,h₁,hs,hn'⟩ := exists_subsuperset_card_eq hl
    (card_le_two.trans (show 2≤n by omega)) (by omega)
  have hs' : Sample S g h k r := ⟨hg.1,hd,hk,by omega,hs,by omega⟩
  exact ⟨S,hs'.unit,h₁ (by simp),h₁ (by simp),hn',by rw [card_lines,hs'.count,he]⟩

theorem full_family (hn : 5≤n) (ht : FullBranch n N) : Family n (2*n-4) := by
  obtain ⟨h,k,hk,hh,hm,-⟩ := ht
  have hi : h≤2*(k*h) := by
    rw [←mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hc := hm
  rw [Nat.sub_mul,one_mul,mul_assoc] at hc
  exact dense hn (by omega) (show Counts n (2*n-4) h k (k*h-n) from
    ⟨by omega,hk,by omega,by omega,by omega⟩)

theorem cut_family (hn : 5≤n) (hk : 2≤k) (he : Even h)
    (hc : (2*k-1)*h+2=2*n) (ho : ∃ d, 1<d ∧ Odd d ∧ d∣h) : Family n (2*n-4) := by
  have hh : 0<h := Nat.pos_of_mul_pos_left (show 0<(2*k-1)*h by omega)
  obtain ⟨S,δ,f⟩ := cut_exists hh he ho
  refine ⟨∅,?_⟩
  intro g hg _
  have ht := extend_sub (g:=g) f.sub (show 0<k by omega)
  have hd := hg.sep hh (2*k-1)
  have hs := extend_size f (by omega : 0<k) hh (unit_ne hg.1) hd
  refine ⟨Critical.extend S g h k,fun _ ha => layers_unit hh hg.1 _ (ht ha),
    mem_union_left _ f.one,mem_union_right _ (mem_sdiff.mpr ⟨layers_gen hk hh,?_⟩),
    by omega,?_⟩
  · exact fun ht => hg.2 h hh ((mem_roots hh).mp ht)
  have hv : ({1,δ} : Finset ℂ)⊆layers g h (2*k-1) := by
    refine (insert_subset_iff.mpr ⟨one_mem_roots hh,singleton_subset_iff.mpr f.second⟩ :
      ({1,δ} : Finset ℂ)⊆roots h).trans (layers_roots (by omega))
  rw [card_lines,←prod_card,extend_labels f (by omega) hh hg.1 hd,card_sdiff_of_subset hv,
    card_pair f.ne.symm,layers_size hh (unit_ne hg.1) hd le_rfl]
  omega

def Low (n m : ℕ) := ∃ p, Nat.Prime p ∧ Odd p ∧ p∣m ∧ 2*n≤m+m/p

theorem low_family (hn : 5≤n) (hm : m+5≤2*n) (ht : Low n m) : Family n m := by
  obtain ⟨p,hp,ho,hd,hb⟩ := ht
  obtain ⟨_,_,hc⟩ := of_prime hm hp ho hd hb
  exact dense hn (by omega) hc

end Turn.Moduli

end Directions
