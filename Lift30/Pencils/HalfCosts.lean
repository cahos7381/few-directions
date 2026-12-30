/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfFan

/-!
# Union bounds for two or more pole fans on a finite number of layers
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
open Chord LinearBound _root_.Directions.Torsion

variable {h u v : ℕ} {P A B T U V I Z : Finset ℂ} {p q : ℂ}

/-- Fresh directions from any vertex subset of the specified phase classes. -/
theorem cost (hh : 0<h) (hp : p≠0) (ho : ‖p‖≠1) (hu : ∀ x∈A, ‖x‖=1)
    (ha : ∀ x∈A, x^h∈U) (hb : ∀ z∈Z, (-z)^h∈V)
    (hi : Set.InjOn (fun x : ℂ => x^2) ↑U) (hz : codes A ⊆ Z) :
    A.card ≤ (A.image (fan p) \ Z).card + (12*U.card*V.card+2) := by
  let S := A.filter fun x => fan p x∈Z
  let T := A.filter fun x => fan p x∉Z
  have hl : S.card ≤ 12*U.card*V.card+2 :=
    total hh hp ho (fun _ hx => hu _ (mem_filter.mp hx).1)
      (fun _ hx => ha _ (mem_filter.mp hx).1)
      (fun _ hx => hb _ (mem_filter.mp hx).2) hi
  have ht : T.card ≤ (A.image (fan p) \ Z).card := by
    apply card_le_card_of_injOn (fan p)
    · intro x hx
      obtain ⟨hx,hn⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨mem_image_of_mem _ hx,hn⟩
    intro x hx y hy he
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    have hy := (mem_filter.mp hy).1
    by_contra hne
    apply hn
    rw [fan_chord (p:=p) (x:=x) (y:=y) (fun e => ho (e.symm ▸ hu _ hx))
      (fun e => ho (e.symm ▸ hu _ hy)) hne he]
    exact hz (code_sub_mem hy hx (Ne.symm hne))
  have hs : S.card+T.card=A.card := card_filter_add_card_filter_not (s:=A) (fun x => fan p x∈Z)
  omega

theorem sharing (hh : 0<h) (hp : p≠0) (ho : ‖p‖≠1) (hq : q≠0) (hr : ‖q‖≠1)
    (hne : p^2 ≠ q^2) (hu : ∀ x∈A, ‖x‖=1) (hv : ∀ x∈B, ‖x‖=1)
    (ha : ∀ x∈A, x^h∈U) (hb : ∀ x∈B, x^h∈V) :
    (A.image (fan p) ∩ B.image (fan q)).card ≤ 56*U.card*V.card := by
  let S := A.image (fan p) ∩ B.image (fan q)
  choose! x hx using fun d (hd : d ∈ S) => mem_image.mp (mem_inter.mp hd).1
  choose! y hy using fun d (hd : d ∈ S) => mem_image.mp (mem_inter.mp hd).2
  let f (d : ℂ) := (x d^h,y d^h)
  have hs : (↑S : Set ℂ).MapsTo f (↑(U ×ˢ V)) := fun d hd =>
    mem_product.mpr ⟨ha _ (hx d hd).1,hb _ (hy d hd).1⟩
  have bound (s : ℂ × ℂ) : (S.filter (fun d => f d=s)).card ≤ 56 := by
    let T := S.filter (fun d => f d=s)
    rcases eq_empty_or_nonempty T with he|⟨e,he⟩
    · change T.card≤56
      rw [he,card_empty];decide
    have ht : T ⊆ S := filter_subset ..
    have hx' (d) (hd : d ∈ T) := hu _ (hx d (ht hd)).1
    have hy' (d) (hd : d ∈ T) := hv _ (hy d (ht hd)).1
    have hn := unit_ne (hx' _ he)
    have hm := unit_ne (hy' _ he)
    have hc : Arcs T x y h := by
      refine ⟨hx',hy',(x e)⁻¹,(y e)⁻¹,inv_ne_zero hn,inv_ne_zero hm,?_⟩
      intro d hd
      have ha : f d=f e := (mem_filter.mp hd).2.trans (mem_filter.mp he).2.symm
      obtain ⟨ha,hb⟩ := Prod.mk.inj ha
      refine ⟨?_,?_⟩
      · rw [mem_roots hh,mul_pow,inv_pow,ha,inv_mul_cancel₀ (pow_ne_zero _ hn)]
      rw [mem_roots hh,mul_pow,inv_pow,hb,inv_mul_cancel₀ (pow_ne_zero _ hm)]
    refine matching hh hc ?_ ?_ hp ho hq hr hne (fun d hd =>
      (hx d (ht hd)).2.trans (hy d (ht hd)).2.symm)
    · intro i hi j hj e
      exact (hx i (ht hi)).2.symm.trans ((congrArg (fan p) e).trans (hx j (ht hj)).2)
    intro i hi j hj e
    exact (hy i (ht hi)).2.symm.trans ((congrArg (fan q) e).trans (hy j (ht hj)).2)
  rw [card_eq_sum_card_fiberwise hs]
  refine le_trans (sum_le_sum (fun s _ => bound s)) ?_
  rw [sum_const,nsmul_eq_mul,card_product]
  simp only [Nat.cast_id]
  exact le_of_eq (by ring)

/-- Sum a family of lower estimates, charging each intersection once. -/
theorem accumulate (F : ℂ → Finset ℂ) (l : ℂ → ℕ)
    (hcost : ∀ p ∈ I, l p ≤ (F p).card + v)
    (hshare : ∀ p ∈ I, ∀ q ∈ I, p≠q → (F p ∩ F q).card ≤ 2*u)
    (hdis : ∀ p ∈ I, Disjoint (F p) Z) :
    Z.card + (∑ p∈I, l p) + u*I.card ≤
      (Z ∪ I.biUnion F).card + v*I.card + u*I.card^2 := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert p I hp ih =>
    have hs := subset_insert p I
    have h₀ := ih (fun _ h => hcost _ (hs h)) (fun _ h _ h' => hshare _ (hs h) _ (hs h'))
      (fun _ h => hdis _ (hs h))
    have hm := mem_insert_self p I
    have hl : (F p ∩ I.biUnion F).card ≤ I.card*(2*u) := by
      have hsub : F p ∩ I.biUnion F ⊆ I.biUnion (fun q => F p ∩ F q) := by
        intro x hx
        obtain ⟨hx,hx'⟩ := mem_inter.mp hx
        obtain ⟨q,hq,hx'⟩ := mem_biUnion.mp hx'
        exact mem_biUnion.mpr ⟨q,hq,mem_inter.mpr ⟨hx,hx'⟩⟩
      exact (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ (fun q hq =>
        hshare p hm q (hs hq) (fun e => hp (e.symm ▸ hq))))
    have ht := card_union_add_card_inter (F p) (Z ∪ I.biUnion F)
    rw [inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp (hdis p hm),empty_union] at ht
    rw [sum_insert hp,card_insert_of_notMem hp,biUnion_insert,union_left_comm]
    linarith only [h₀,ht,hl,hcost p hm]

theorem budget (S : ℂ → Finset ℂ) (hh : 0<h) (hu : U.card≤u) (hv : V.card≤v)
    (ha : ∀ p∈I, ∀ x∈S p, ‖x‖=1 ∧ x^h∈U) (hb : ∀ z∈Z, (-z)^h∈V)
    (hi : Set.InjOn (fun x : ℂ => x^2) ↑U)
    (hp : ∀ p∈I, p≠0 ∧ ‖p‖≠1) (hq : Set.InjOn symmetry ↑I)
    (hz : ∀ p∈I, codes (S p) ⊆ Z) (hs : Z ⊆ codes P)
    (hf : ∀ p∈I, (S p).image (fan p) ⊆ codes P) :
    Z.card + (∑ p∈I, (S p).card) + 28*u^2*I.card ≤
      (codes P).card + (12*u*v+2)*I.card + 28*u^2*I.card^2 := by
  let F (p : ℂ) := (S p).image (fan p) \ Z
  have hsub : Z ∪ I.biUnion F ⊆ codes P := by
    apply union_subset hs
    intro d hd
    obtain ⟨p,hp,hd⟩ := mem_biUnion.mp hd
    exact hf p hp (mem_sdiff.mp hd).1
  refine le_trans (accumulate F (fun p => (S p).card) ?_ ?_ ?_)
    (Nat.add_le_add_right (Nat.add_le_add_right (card_le_card hsub) _) _)
  · intro p h
    have hc := cost hh (hp p h).1 (hp p h).2 (fun x hx => (ha p h x hx).1)
      (fun x hx => (ha p h x hx).2) hb hi (hz p h)
    exact hc.trans (Nat.add_le_add_left (Nat.add_le_add_right
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) hv) _) _)
  · intro p hp' q hq' hn
    have hn' : p^2 ≠ q^2 := fun he => hn (hq hp' hq' he)
    have hle := sharing hh (hp _ hp').1 (hp _ hp').2 (hp _ hq').1 (hp _ hq').2 hn'
      (fun x hx => (ha p hp' x hx).1) (fun x hx => (ha q hq' x hx).1)
      (fun x hx => (ha p hp' x hx).2) (fun x hx => (ha q hq' x hx).2)
    refine (card_le_card (inter_subset_inter sdiff_subset sdiff_subset)).trans (hle.trans ?_)
    rw [show 2*(28*u^2) = 56*u*u by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) hu
  exact fun _ _ => disjoint_left.mpr fun _ hx h => (mem_sdiff.mp hx).2 h

end HalfFan

end Directions.BandGap.Lift

