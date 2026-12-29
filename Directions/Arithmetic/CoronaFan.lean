module

public import Directions.Arithmetic.CoronaBase

/-!
# Extending a partial first layer by whole layers
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Critical

open scoped Classical Pointwise
open Wiring Turn Phase Signed Turn.Petals Turn.Shapes
variable {P Q S V R : Finset ℂ} {F L : PlaneMap}
    {A B C X Y H U W T : Finset ℂˣ} {x y z p q a b c d w v t u : ℂˣ}
    {g α β : ℂ} {i j k l h n m N r : ℕ}


variable {δ : ℂ}

def extend (S : Finset ℂ) (g : ℂ) (h k : ℕ) :=
  S ∪ (layers g h k \ roots h)

theorem extend_sub (hs : S⊆roots h) (hk : 0<k) : extend S g h k⊆layers g h k :=
  union_subset (hs.trans (layers_roots hk)) sdiff_subset

theorem extend_root (ha : α∈extend S g h k) (hr : α∈roots h) : α∈S :=
  (mem_union.mp ha).resolve_right fun h => (mem_sdiff.mp h).2 hr

theorem extend_size (f : Cut S h δ) (hk : 0<k) (hh : 0<h) (hg : g≠0)
    (hd : Distinct (g^h) (2*k-1)) : 2*(extend S g h k).card=(2*k-1)*h+2 := by
  have hs : Disjoint S (layers g h k \ roots h) :=
    disjoint_left.mpr fun a ha hb => (mem_sdiff.mp hb).2 (f.sub ha)
  have ht := card_sdiff_add_card_eq_card (layers_roots (g:=g) (h:=h) hk)
  rw [layers_size hh hg hd (by omega),card_roots hh] at ht
  rw [extend,card_union_of_disjoint hs,Nat.sub_mul,one_mul,mul_assoc]
  have := f.size
  omega

theorem initial_pair (hh : 0<h) (hg : g≠0) (hd : Distinct (g^h) (2*k-1))
    (ha : α∈layers g h k) (hb : β∈layers g h k) (he : α*β∈roots h) :
    α∈roots h ∧ β∈roots h := by
  obtain ⟨i,hi,u,hu,rfl⟩ := mem_layers.mp ha
  obtain ⟨j,hj,v,hv,rfl⟩ := mem_layers.mp hb
  rw [mul_mul_mul_comm,←pow_add] at he
  have hw := (coord_inj hg hd hh (show i+j<2*k-1 by omega) (show 0<2*k-1 by omega)
    (mul_mem_roots hh hu hv) he (by simp)).1
  rw [show i=0 by omega,show j=0 by omega,pow_zero,one_mul,one_mul]
  exact ⟨hu,hv⟩

theorem extend_labels (f : Cut S h δ) (hk : 0<k) (hh : 0<h) (hg : ‖g‖=1)
    (hd : Distinct (g^h) (2*k-1)) :
    products (extend S g h k) = layers g h (2*k-1) \ {1,δ} := by
  have hs := extend_sub (g:=g) f.sub hk
  have hu : UnitSet (extend S g h k) := fun a ha => layers_unit hh hg _ (hs ha)
  have ht : products (extend S g h k)⊆layers g h (2*k-1) \ {1,δ} := by
    intro z hz
    obtain ⟨a,ha,b,hb,hn,rfl⟩ := (mem_products hu).mp hz
    refine mem_sdiff.mpr ⟨(layers_mul hh hk).subset (mul_mem_mul (hs ha) (hs hb)),?_⟩
    intro he
    rw [mem_insert,mem_singleton] at he
    have hz : a*b∈roots h := he.elim (fun h => h.symm ▸ one_mem_roots hh)
      (fun h => h.symm ▸ f.second)
    obtain ⟨hx,hy⟩ := initial_pair hh (unit_ne hg) hd (hs ha) (hs hb) hz
    exact hn (f.forbid a (extend_root ha hx) b (extend_root hb hy) he)
  refine eq_of_subset_of_card_le ht ?_
  have hl := lower_products hu (mem_union_left _ f.one)
    (fun h => (mem_sdiff.mp (ht h)).2 (by simp))
  have hv : ({1,δ} : Finset ℂ)⊆layers g h (2*k-1) := by
    refine (insert_subset_iff.mpr ⟨one_mem_roots hh,singleton_subset_iff.mpr f.second⟩ :
      ({1,δ} : Finset ℂ)⊆roots h).trans (layers_roots (by omega))
  rw [card_sdiff_of_subset hv,card_pair f.ne.symm,layers_size hh (unit_ne hg) hd le_rfl]
  rw [extend_size f hk hh (unit_ne hg) hd] at hl
  omega

end Turn.Critical

end Directions
