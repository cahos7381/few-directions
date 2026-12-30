module

public import Addenda.Results.Mirror

/-!
# A rational multiple of a chord determines both ends at odd order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Duo

open LinearBound Third Trim

variable {P Q A B X T : Finset ℂ} {p q x y u v z c t : ℂ} {n D h m k : ℕ}

local notation "C₀" => (fun z : ℂ => ‖z‖ = 1)

/-- All the nonzero rational directions of the differences are distinct,
up to reversing the ordered pairs. The origin can be included. -/
theorem odd_chord (hh : Odd h) (ht : t ≠ 0) (hn : 0 < n) (hm : 0 < m)
    (hx : x ∈ insert 0 (roots h)) (hy : y ∈ insert 0 (roots h))
    (hu : u ∈ insert 0 (roots h)) (hv : v ∈ insert 0 (roots h))
    (e : y-x = n • t) (e' : v-u = m • t) : x = u ∧ y = v := by
  have h₀ : 0 < h := by obtain ⟨j,hj⟩ := hh;omega
  obtain ⟨f,hf,hpow⟩ := Torsion.transport h₀ (Nat.coprime_two_left.mpr hh)
    (one_ne_zero : (1:ℂ) ≠ 0)
  have hs (x) (hx : x ∈ insert 0 (roots h)) : f x = x^2 := by
    rcases mem_insert.mp hx with rfl|hx
    · simp
    simpa only [mul_one,hf] using hpow x hx 1
  have scale (x y : ℂ) (hx : x ∈ insert 0 (roots h)) (hy : y ∈ insert 0 (roots h))
      (l : ℕ) (hl : 0 < l) (e : y-x = l • t) : y+x = f t/t := by
    have H := congrArg f e
    rw [map_sub,hs _ hx,hs _ hy,map_nsmul,nsmul_eq_mul] at H
    rw [nsmul_eq_mul] at e
    rw [eq_div_iff ht]
    apply mul_left_cancel₀ (show (l:ℂ) ≠ 0 by exact_mod_cast hl.ne')
    linear_combination H - (y+x)*e
  have ha := (scale _ _ hx hy n hn e).trans (scale _ _ hu hv m hm e').symm
  have hb := congrArg f ha
  rw [map_add,map_add,hs _ hx,hs _ hy,hs _ hu,hs _ hv] at hb
  have hw : (x-u)*(x-v) = 0 := by
    linear_combination hb/2 + (x-y-u-v)/2 * ha
  rcases mul_eq_zero.mp hw with he|he
  · have := sub_eq_zero.mp he
    exact ⟨this,by linear_combination ha - he⟩
  have hbad : ((n:ℂ)+m)*t = 0 := by
    rw [nsmul_eq_mul] at e e'
    linear_combination ha - 2*he - e - e'
  exact (mul_ne_zero (by exact_mod_cast (show n+m ≠ 0 by omega)) ht hbad).elim


open scoped Classical

def reaches (t : ℂ) (X : Finset ℂ) :=
  X.filter (fun x => ∃ n : ℕ, 0 < n ∧ x+n • t ∈ X)

theorem odd_reaches (hh : Odd h) (ht : t ≠ 0) :
    (reaches t (insert 0 (roots h))).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro x hx y hy
  obtain ⟨hx,n,hn,hx'⟩ := mem_filter.mp hx
  obtain ⟨hy,m,hm,hy'⟩ := mem_filter.mp hy
  exact (odd_chord hh ht hn hm hx hx' hy hy' (by abel) (by abel)).1

theorem new_end {X : Finset ℂ} (hx : x ∈ reaches t (insert p X) \ reaches t X) :
    ∃ n : ℕ, x+n • t = p := by
  obtain ⟨hx,he⟩ := mem_sdiff.mp hx
  obtain ⟨hx,n,hn,hx'⟩ := mem_filter.mp hx
  rcases mem_insert.mp hx with rfl|hx
  · exact ⟨0,by simp⟩
  exact ⟨n,(mem_insert.mp hx').resolve_right (fun hy =>
    he (mem_filter.mpr ⟨hx,n,hn,hy⟩))⟩

theorem reaches_prior (ht : t ≠ 0)
    (hx : x ∈ reaches t (insert p X) \ reaches t X)
    (hy : y ∈ reaches t (insert p X) \ reaches t X)
    (ex : x+n • t = p) (ey : y+m • t = p) : n ≤ m := by
  by_contra! h
  have hn : 0 < n := by omega
  have h₀ : x ≠ p := by
    intro hx
    rw [hx,add_eq_left,nsmul_eq_mul] at ex
    exact mul_ne_zero (by exact_mod_cast hn.ne') ht ex
  have hX := (mem_insert.mp (mem_filter.mp (mem_sdiff.mp hx).1).1).resolve_left h₀
  apply (mem_sdiff.mp hx).2
  apply mem_filter.mpr
  refine ⟨hX,?_⟩
  have hxy : x+(n-m) • t = y := by
    apply add_right_cancel (b := m • t)
    rw [add_assoc,←add_smul,Nat.sub_add_cancel h.le,ex,ey]
  obtain ⟨hy',l,hl,hy''⟩ := mem_filter.mp (mem_sdiff.mp hy).1
  rcases mem_insert.mp hy' with h'|h'
  · have hnz : y+l • t ≠ p := by
      rw [h',ne_eq,add_eq_left,nsmul_eq_mul]
      exact mul_ne_zero (by exact_mod_cast hl.ne') ht
    exact ⟨n-m+l,by omega,by rw [add_smul,← add_assoc,hxy];exact
      (mem_insert.mp hy'').resolve_left hnz⟩
  exact ⟨n-m,by omega,hxy.symm ▸ h'⟩

theorem reaches_insert (X : Finset ℂ) (p : ℂ) (ht : t ≠ 0) :
    (reaches t (insert p X)).card ≤ (reaches t X).card + 1 := by
  have hb : (reaches t (insert p X) \ reaches t X).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro x hx y hy
    obtain ⟨n,ex⟩ := new_end hx
    obtain ⟨m,ey⟩ := new_end hy
    have h := le_antisymm (reaches_prior ht hx hy ex ey) (reaches_prior ht hy hx ey ex)
    rw [h] at ex
    exact add_right_cancel (ex.trans ey.symm)
  have := card_le_card (show reaches t (insert p X) ∩ reaches t X ⊆ reaches t X from
    inter_subset_right)
  have := card_sdiff_add_card_inter (reaches t (insert p X)) (reaches t X)
  omega

theorem reaches_union (X T : Finset ℂ) (ht : t ≠ 0) :
    (reaches t (X ∪ T)).card ≤ (reaches t X).card + T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    rw [card_insert_of_notMem hp,union_insert]
    have := reaches_insert (X ∪ T) p ht
    omega

end Duo

end Directions
