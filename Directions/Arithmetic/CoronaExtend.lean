module

public import Directions.Arithmetic.CoronaFan

/-!
# Realizing the two missing squares at the required least order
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

theorem short_step (hh : 0<h) (hg : IsPrimitiveRoot g N) (hl : l*h≤N) :
    Distinct (g^h) l := by
  intro j hj hj' he
  apply hg.pow_ne_one_of_pos_of_lt (Nat.mul_pos hj hh).ne'
    ((Nat.mul_lt_mul_of_pos_right hj' hh).trans_le hl)
  rw [mul_comm,pow_mul,he]

theorem extend_order (f : Cut S h δ) (hk : 0<k) (hh : 0<h)
    (hb : (2*k-1)*h≤N) (hs : h∣N) (hg : IsPrimitiveRoot g N)
    (ho : k=1 → N=h) (hn : 5≤(extend S g h k).card) : ExactOrder (extend S g h k) N := by
  have hN : 0<N := (Nat.mul_pos (show 0<2*k-1 by omega) hh).trans_le hb
  have hx := (extend_sub (g:=g) f.sub hk).trans (layers_sub hh hN hs hg.pow_eq_one)
  have hf := plain_fit hx
  rcases (show 1≤k by omega).eq_or_lt with h₁|h₂
  · have hl := extend_size f hk hh (hg.ne_zero hN.ne') (short_step hh hg hb)
    rw [show 2*k-1=1 by omega,one_mul] at hl
    exact over_half hn hN (by have := ho h₁.symm;omega) hf
  have ht : g∉roots h := by
    intro ht
    have ht' := Nat.mul_le_mul_right h (show 2≤2*k-1 by omega)
    exact hg.pow_ne_one_of_pos_of_lt hh.ne' (show h<N by omega) ((mem_roots hh).mp ht)
  have hy : g∈extend S g h k := mem_union_right _ (mem_sdiff.mpr ⟨layers_gen h₂ hh,ht⟩)
  refine ⟨hN,fun j hj => ⟨?_,hf.more hN hj⟩⟩
  rintro ⟨L,hL⟩
  exact need_factor hj hn (fun _ hx' => roots_unit hN (hx hx')) hg
    (mem_union_left _ f.one) hy hL

def Witness (n N : ℕ) :=
  ∃ P : Finset ℂ, P.card=n ∧ (lines P).card+4=2*n ∧ ExactOrder P N

theorem twin_realize (hn : 5≤n) (hb : 2*n≤N+2) (he : Even N)
    (ht : TwinBranch n N) : Witness n N := by
  rcases ht with ha | ⟨h,k,hk,hh,hm,hs,h₁,ho⟩
  · obtain ⟨P,hp,-,-,hd,-,ht⟩ := two_runs (h:=N) hn (by omega) ha he
    exact ⟨P,hp,by omega,ht⟩
  have hp : 0<h := Nat.pos_of_mul_pos_left (show 0<(2*k-1)*h by omega)
  have hN : 0<N := by omega
  obtain ⟨S,δ,f⟩ := cut_exists hp hh ho
  let g := cexp (2*Real.pi*Complex.I/N)
  have hg : IsPrimitiveRoot g N := isPrimitiveRoot_exp _ hN.ne'
  have hu := roots_unit hN ((mem_roots hN).mpr hg.pow_eq_one)
  have hkn : (2*k-1)*h≤N := by omega
  have hd := short_step hp hg hkn
  have hc := extend_size f hk hp (unit_ne hu) hd
  refine ⟨extend S g h k,by omega,?_,extend_order f hk hp hkn hs hg h₁ (by omega)⟩
  have hv : ({1,δ} : Finset ℂ)⊆layers g h (2*k-1) := by
    refine (insert_subset_iff.mpr ⟨one_mem_roots hp,singleton_subset_iff.mpr f.second⟩ :
      ({1,δ} : Finset ℂ)⊆roots h).trans (layers_roots (by omega))
  rw [card_lines,←prod_card,extend_labels f hk hp hu hd,card_sdiff_of_subset hv,
    card_pair f.ne.symm,layers_size hp (unit_ne hu) hd le_rfl]
  omega

theorem full_realize (hn : 5≤n) (hb : 2*n≤N+2) (ht : FullBranch n N) : Witness n N := by
  obtain ⟨h,k,hk,hh,hm,hs⟩ := ht
  have hi : h≤2*(k*h) := by
    rw [←mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have ha := hm
  rw [Nat.sub_mul,one_mul,mul_assoc] at ha
  have hc : Counts n ((2*k-1)*h) h k (k*h-n) :=
    ⟨by omega,hk,by omega,rfl,by omega⟩
  have hp : 0<N := by omega
  let g := cexp (2*Real.pi*Complex.I/N)
  have hg : IsPrimitiveRoot g N := isPrimitiveRoot_exp _ hp.ne'
  have hu := roots_unit hp ((mem_roots hp).mpr hg.pow_eq_one)
  have hd := order_step hc (by omega) hs hg
  have hl := layers_size (by omega : 0<h) (unit_ne hu) hd (show k≤2*k by omega)
  obtain ⟨S,hS,hc'⟩ := exists_subset_card_eq (by omega : n≤(layers g h k).card)
  have f : Sample S g h k (k*h-n) := ⟨hu,hd,hk,by omega,hS,by omega⟩
  exact ⟨S,hc',by rw [card_lines,f.count,hm],
    f.exact (F:=AffineEquiv.refl ℝ ℂ) (by simp) (by omega) hp hs hg⟩

theorem sufficient (hn : 5≤n) (ht : Feasible n N) : Witness n N := by
  rcases ht with he|⟨hb,he,ha|ht⟩
  · obtain ⟨P,hp,-,-,hd,-,ht⟩ :=
      realized_polygon (m:=N) hn (by omega) (by omega) (k:=0) (by omega)
    exact ⟨P,hp,by omega,ht⟩
  · exact full_realize hn hb ha
  exact twin_realize hn hb he ht

end Turn.Critical

end Directions
