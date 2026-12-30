module

public import Addenda.Counting.Corona28OppositePairs

/-!
# Antipode-free binary words before requiring trivial period
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {P Q U V X Y C D T S A B : Finset ℂ} {h q k r n m e : ℕ} {a b c d g v z x y : ℂ}


namespace Opposite

def freeBits (k : ℕ) (d : ℂ) :=
  (roots k).powerset.filter (fun X => AntipodeFree (decode k d X))

theorem in_freeBits :
    X∈freeBits k d ↔ X⊆roots k ∧ AntipodeFree (decode k d X) := by
  rw [freeBits,mem_filter,mem_powerset]

theorem free_toggle (s : Bands.Choice Y k d) :
    AntipodeFree Y ↔ ∀ x∈roots k, -x∈Y ↔ x∉Y := by
  constructor
  · intro hf x hx
    have he : -x∈Y ↔ x∈Bands.flip d Y := by
      conv_lhs => rw [←s.fixed.mpr hf,mem_neg',neg_neg]
    have hm : Bands.flip d Y=roots (2*k) \ Y := s.mirror_image
    rw [he,hm,mem_sdiff,and_iff_right (pos_sub s.positive hx)]
  intro ht y hy hn
  rcases halves s.positive s.sign (s.sub hy) with hx|hx
  · exact (ht y hx).mp hn hy
  have he := (ht _ hx).mpr (fun h => (s.toggle (s.sub hy)).mp h hy)
  rw [←div_neg] at he
  exact (s.toggle (s.sub hn)).mp he hn

theorem even_free (hk : 0<k) (he : Even k) (hd : d^k= -1) :
    (freeBits k d).card=2^((k+1)/2) := by
  have hm (x : ℂ) (hx : x∈roots k) : -x∈roots k := by
    rw [mem_roots hk,he.neg_pow]
    exact (mem_roots hk).mp hx
  have hn (x : ℂ) (hx : x∈roots k) : -x≠x :=
    fun h => unit_ne (roots_unit hk hx) (neg_eq_self.mp h)
  have hp : Pairing (roots k) (-·) False :=
    ⟨hm,fun _ _ => neg_neg _,fun x hx _ _ h _ => (hn x hx h).elim,hn⟩
  have hf : freeBits k d=table (roots k) (-·) False := by
    ext X
    rw [in_freeBits,table,mem_filter,mem_powerset]
    apply and_congr_right
    intro hs
    rw [free_toggle (choosing hk hd hs),matchesRule]
    apply forall_congr'
    intro x
    apply forall_congr'
    intro hx
    rw [read_bit hk hd (hm _ hx),read_bit hk hd hx]
    simp
  rw [hf,hp.count,card_roots hk]

theorem odd_free (ho : Odd k) (hd : d^k= -1) :
    (freeBits k d).card=2^((k+1)/2) := by
  let f := fun x => -(d/x)
  have hk := ho.pos
  have hn := unit_ne (roots_unit (by omega : 0<2*k) (double_root hk hd))
  have hm (x : ℂ) (hx : x∈roots k) : f x∈roots k := by
    rw [mem_roots hk,show f x= -(d/x) from rfl,ho.neg_pow,back_pow hk hd hx,neg_neg]
  have ht (x : ℂ) : d/f x= -x := by rw [show f x= -(d/x) from rfl,div_neg,div_div_cancel₀ hn]
  have hs (x : ℂ) (hx : x∈roots k) (he : f x=x) : x^2= -d := by
    rw [show f x= -(d/x) from rfl,←neg_div] at he
    rw [pow_two,←(div_eq_iff (unit_ne (roots_unit hk hx))).mp he]
  have hp : Pairing (roots k) f True := by
    refine ⟨hm,fun x _ => by rw [show f (f x)= -(d/f x) from rfl,ht,neg_neg],?_,
      fun _ _ _ => trivial⟩
    intro x hx y hy hf hg
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hs _ hx hf).trans (hs _ hy hg).symm) with h|rfl
    · exact h
    rw [mem_roots hk,ho.neg_pow,(mem_roots hk).mp hy] at hx
    norm_num at hx
  have hf : freeBits k d=table (roots k) f True := by
    ext X
    rw [in_freeBits,table,mem_filter,mem_powerset]
    apply and_congr_right
    intro hu
    have s := choosing hk hd hu
    rw [free_toggle s,matchesRule]
    apply forall_congr'
    intro x
    apply forall_congr'
    intro hx
    have hv := s.toggle (pos_sub hk (hm x hx))
    rw [ht,read_bit hk hd (hm _ hx)] at hv
    rw [hv,read_bit hk hd hx,not_iff_not,iff_true]
  rw [hf,hp.count,card_roots hk]

theorem bits_count (hk : 0<k) (hd : d^k= -1) :
    (freeBits k d).card=2^((k+1)/2) := by
  rcases Nat.even_or_odd k with he|ho
  · exact even_free hk he hd
  exact odd_free ho hd

end Opposite

end Directions.Corona
