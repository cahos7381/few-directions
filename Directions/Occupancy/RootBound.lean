module

public import Directions.Occupancy.RootSigns

/-!
# Eighteen root pairs on a nondegenerate fractional linear graph

The sign descent bounds the part with nonzero right side by sixteen.
At most two other inputs satisfy the same relation.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Mobius

variable {h m : ℕ} {S : Finset ℂ} {X Y : ℂ → ℂ} {A B C : ℂ}

namespace Graph

theorem compress (g : Graph S (2*m) X Y A B C) (hm : 0 < m) (he : Even m)
    (hn : ∀ i ∈ S, X i+Y i*C ≠ 0) (hs : 8 < S.card) :
    ∃ X' Y' : ℂ → ℂ, ∃ a b c : ℂ, Graph S m X' Y' a b c ∧ ∀ i ∈ S, X' i+Y' i*c ≠ 0 := by
  obtain ⟨s,t,h⟩ := g.stable hm he hn hs
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < S.card by omega)
  let u := (X j)⁻¹
  let v := (Y j)⁻¹
  have hu : u ≠ 0 := inv_ne_zero (unit_ne (roots_unit (by omega) (g.left _ hj)))
  have hv : v ≠ 0 := inv_ne_zero (unit_ne (roots_unit (by omega) (g.right _ hj)))
  refine ⟨fun i => u*X i,fun i => v*Y i,u*A,B/v,u*C/v,
    ⟨?_,?_,?_,?_,div_ne_zero g.bn hv,div_ne_zero (mul_ne_zero hu g.cn) hv,?_⟩,?_⟩
  · exact fun _ hi _ hj hh => g.inj hi hj (mul_left_cancel₀ hu hh)
  · intro i hi
    rw [mem_roots hm,mul_pow,(h i hi).1,←(h j hj).1,←mul_pow]
    rw [show u*X j = 1 from inv_mul_cancel₀ (unit_ne (roots_unit (by omega) (g.left _ hj))),
      one_pow]
  · intro i hi
    rw [mem_roots hm,mul_pow,(h i hi).2,←(h j hj).2,←mul_pow]
    rw [show v*Y j = 1 from inv_mul_cancel₀ (unit_ne (roots_unit (by omega) (g.right _ hj))),
      one_pow]
  · intro i hi
    field_simp
    linear_combination g.rel i hi
  · rw [←mul_div_assoc,mul_assoc]
    intro he'
    exact g.det (mul_left_cancel₀ hu ((div_left_inj₀ hv).mp he'))
  intro i hi
  dsimp
  rw [mul_comm v, mul_assoc (Y i),mul_div_cancel₀ _ hv,mul_left_comm (Y i),←mul_add]
  exact mul_ne_zero hu (hn i hi)

theorem twice_odd (g : Graph S (2*m) X Y A B C) (hm : Odd m) : S.card ≤ 16 := by
  have hm' : 0 < m := by obtain ⟨k,hk⟩ := hm;omega
  have hh : 0 < 2*m := by omega
  have hd : (m+2).Coprime (2*m) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.coprime_add_self_left,Nat.coprime_two_right];exact hm
    rw [Nat.coprime_self_add_left,Nat.coprime_two_left];exact hm
  obtain ⟨a,b,c,hr⟩ := transport (A := A) (B := B) (C := C) hh hd
  obtain ⟨s,t,h₁,_,T,hT,hl,hf⟩ := g.signs hm'
  have hu : T.card ≤ 4 := by
    refine g.quartic (a := a) (b := b) (c := c) (t := t) (nonzero_sign h₁) hT ?_
    intro i hi
    simpa only [pow_add,(hf i hi).1,(hf i hi).2] using
      hr _ (g.left _ (hT hi)) _ (g.right _ (hT hi)) (g.rel _ (hT hi))
  omega

theorem odd (g : Graph S h X Y A B C) (ho : Odd h) : S.card ≤ 4 := by
  have hh : 0 < h := by obtain ⟨k,hk⟩ := ho;omega
  obtain ⟨a,b,c,hr⟩ := transport (A := A) (B := B) (C := C) hh
    (Nat.coprime_two_left.mpr ho)
  exact g.quartic (a := a) (b := b) (c := c) (t := 1) one_ne_zero (Subset.refl _)
    (fun i hi => by simpa only [one_mul] using hr _ (g.left _ hi) _ (g.right _ hi) (g.rel _ hi))

theorem bound (g : Graph S h X Y A B C) (hh : 0 < h)
    (hn : ∀ i ∈ S, X i+Y i*C ≠ 0) : S.card ≤ 16 := by
  induction h using Nat.strong_induction_on generalizing X Y A B C with
  | ind h ih =>
    rcases Nat.even_or_odd h with he|he
    · obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
      rcases Nat.even_or_odd m with he|he
      · by_cases hs : 8 < S.card
        · obtain ⟨X',Y',a,b,c,g',hn'⟩ := g.compress (by omega) he hn hs
          exact ih m (by omega) g' (by omega) hn'
        omega
      exact g.twice_odd he
    exact (g.odd he).trans (by decide)

theorem all (g : Graph S h X Y A B C) (hh : 0 < h) : S.card ≤ 18 := by
  let T := S.filter fun i => X i+Y i*C = 0
  let U := S.filter fun i => ¬X i+Y i*C = 0
  have ht : T.card ≤ 2 := by
    by_contra! hc
    have hs : T ⊆ S := filter_subset ..
    have hn {i j} (hi : i ∈ T) (hj : j ∈ T) (hne : i ≠ j) : X i ≠ X j :=
      fun he => hne (g.inj (hs hi) (hs hj) he)
    have h (i) (hi : i ∈ T) : B*(X i)^2 + 0*X i + (-(A*C)) = 0 := by
      linear_combination -C*(g.rel i (hs hi)) + (X i*B-C)*(mem_filter.mp hi).2
    obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp hc
    exact g.bn (Grid.quadratic_vanish (hn hi hj hij) (hn hi hk hik) (hn hj hk hjk)
      (h i hi) (h j hj) (h k hk)).1
  have hs : U ⊆ S := filter_subset ..
  have gu : Graph U h X Y A B C := ⟨g.inj.mono (coe_subset.mpr hs),fun i hi => g.left _ (hs hi),
    fun i hi => g.right _ (hs hi),fun i hi => g.rel _ (hs hi),g.bn,g.cn,g.det⟩
  have hu := gu.bound hh (fun i hi => (mem_filter.mp hi).2)
  have : T.card+U.card = S.card := card_filter_add_card_filter_not _
  omega

end Graph

end Mobius

end Directions
