/-
Few Directions Project. Apache-2.0.
-/
module

public import CotTrio.EvenSplit

/-!
# Every contact descends whenever the order is divisible by four
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Cotangent
open Chord Polar

variable {p x y z w t u v : ℂ} {V : Finset ℂ} {m h n j : ℕ}

namespace EvenStep
variable {a b c d e f A B C T Z : ℂ}

theorem Six.positive (o : Six p m) (hx : x∈o.U) : x^m=1 := by
  have hh := o.order
  rcases half_sign (show 0<m by omega) (o.roots hx) with h|h
  · exact h
  obtain ⟨⟨v,hv⟩,hu⟩ := o.split (o.no_equal hx h)
  obtain ⟨y,hy,t,ht,hyt⟩ := one_lt_card.mp hu
  obtain ⟨hv',hv₁,hv₂⟩ := mem_filter.mp hv
  obtain ⟨hy',hy₁,_⟩ := mem_filter.mp hy
  obtain ⟨ht',ht₁,_⟩ := mem_filter.mp ht
  obtain ⟨hw',_⟩ := o.paired _ hv'
  have neg_root (z) (hz : z∈o.U) : -z∈Cotangent.roots (2*m) := by
    rw [mem_roots hh,(even_two_mul m).neg_pow,←mem_roots hh]
    exact o.roots hz
  exact (impossible hh o.a_ne o.b_ne
    (o.roots (o.paired _ hy').1) (o.roots (o.paired _ ht').1)
    (o.roots hy') (o.roots hv') (o.roots hw') (neg_root _ hv') (neg_root _ hw')
    (o.away _ (o.paired _ hy').1) (o.away _ (o.paired _ ht').1)
    (o.away _ hy') (o.away _ ht') (o.away _ hv') (o.away _ hw')
    (o.odd_ne hy₁) (o.odd_ne ht₁) (o.odd_ne hv₁) (o.odd_ne hv₂)
    hyt (o.fixed _ hv').symm (o.sum _ hy') (o.sum _ ht') ((add_comm _ _).trans (o.sum _ hv'))
    (o.mix_moved hy) (o.mix_moved ht) (o.neg_moved hv)).elim

theorem even_coset (hh : 0<2*m) (he : Even m) (ho : ‖p‖≠1)
    (ht : Through p 1 1) (hn : 6≤((hits (2*m) p).erase 1).card)
    (hf : ∀ x∈hits (2*m) p, partner p x=x → x=1) :
    ∀ x∈hits (2*m) p, x^m=1 := by
  have hc : (m+1).Coprime (2*m) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_two_right,Nat.odd_iff]
      rw [Nat.even_iff] at he
      omega
    rw [Nat.coprime_self_add_left];exact Nat.coprime_one_left _
  obtain ⟨σ,hσ⟩ := power_galois hh hc
  let A := 2*(conj p/(conj p-1))-2
  have hA : A≠0 := by
    have hp : conj p-1≠0 := by
      intro e
      have h := congrArg norm (sub_eq_zero.mp e)
      rw [Complex.norm_conj,norm_one] at h
      exact ho h
    intro h
    unfold A at h
    field_simp at h
    have : (2:ℂ)=0 := by linear_combination h
    norm_num at this
  let U := (hits (2*m) p).erase 1
  have hi (x) (hx : x∈U) : partner p x∈U ∧ partner p (partner p x)=x := by
    obtain ⟨hy,hz⟩ := mem_erase.mp hx
    obtain ⟨hv,he⟩ := swap_hit hh ho hz
    have hg := ht.partner_eq norm_one ho
    exact ⟨mem_erase.mpr ⟨fun h => hy
      (he.symm.trans ((congrArg (partner p) h).trans hg)),hv⟩,he⟩
  have hu : U⊆roots (2*m) := fun _ hx => (mem_hits.mp (mem_erase.mp hx).2).1
  have hs (x) (hx : x∈U) : value (partner p x)+value x=A := by
    have hx' := (mem_erase.mp hx).1
    have hy' := (mem_erase.mp (hi _ hx).1).1
    rw [plus hy',plus hx']
    unfold A
    linear_combination 2 * Witt.scalar ht ho (hit_chord hh ho (mem_erase.mp hx).2) hx' hy'
  let o : Six p m := {
    U := U
    A := A
    B := σ A
    many := hn
    even := he
    order := hh
    roots := hu
    away := fun _ hx => (mem_erase.mp hx).1
    paired := hi
    fixed := fun x hx h => (mem_erase.mp hx).1 (hf x (mem_erase.mp hx).2 h)
    diameter := fun _ hx => (mem_hits.mp (mem_erase.mp hx).2).2.2
    a_ne := hA
    b_ne := (map_ne_zero_iff σ σ.injective).mpr hA
    sum := hs
    moved := fun x hx => by
      have h := congrArg σ (hs _ hx)
      rwa [map_add,value_map,value_map,hσ _ (hu hx),hσ _ (hu (hi _ hx).1),pow_succ,pow_succ] at h }
  intro x hx
  by_cases h : x=1
  · rw [h,one_pow]
  exact o.positive (mem_erase.mpr ⟨h,hx⟩)

end EvenStep

end Cotangent
