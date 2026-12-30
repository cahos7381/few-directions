/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfSector

/-!
# Excluding the six-point equality case of a strict expansion
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu

variable {d : ℕ} {F : Form}

theorem Strands.impossible (h : Strands d F) : False := by
  have hw := Complex.isPrimitiveRoot_exp 3 (by decide)
  generalize he : Complex.exp _=w at hw
  have hp : w∈roots 3 := (mem_roots (by decide)).mpr hw.pow_eq_one
  have hq : w^2∈roots 3 := by rw [mem_roots (by decide),←pow_mul,mul_comm,pow_mul,hw.pow_eq_one,one_pow]
  obtain ⟨G,hg,hr⟩ := h.reflect
  obtain ⟨a,r,p⟩ := h.sector (one_mem_roots (by decide))
  obtain ⟨b,s,q⟩ := h.sector hp
  obtain ⟨c,t,u⟩ := h.sector hq
  have ho := Nat.coprime_two_left.mp (Nat.Coprime.of_dvd_left (by decide : 2∣6) h.coprime)
  have pair {x a r : ℂ} (h : Pair d F x a r) :
      G.a*(a-r)=G.c*x-G.b*x^2 ∧ G.a*(a*r)=G.d :=
    paired_line h.cubic (no_opposite ho h.first h.second)
      ((hr _ h.cubic _ h.first).1 h.plus) ((hr _ h.cubic _ h.second).2 h.minus)
  obtain ⟨h₁,g₁⟩ := pair p
  obtain ⟨h₂,g₂⟩ := pair q
  obtain ⟨h₃,g₃⟩ := pair u
  have ha : G.a≠0 := by
    intro h₄
    have hb := hg.top.resolve_left (not_not.mpr h₄)
    have hn := unit_ne (roots_unit (by decide) hp)
    apply hw.ne_one (by decide)
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (mul_ne_zero hb hn)
    linear_combination h₂ - w*h₁ - ((b-s)-w*(a-r))*h₄
  have hs : a+b+c=r+s+t := by
    apply mul_left_cancel₀ ha
    linear_combination h₁ + h₂ + h₃ + (G.c - G.b*(w^2-w+1))*(primitive_cube hw)
  have h₀ := triple_cycle hw
  rcases matching h.coprime h.pos p.first q.first u.first p.second q.second u.second
    (mul_left_cancel₀ ha (g₁.trans g₂.symm)) (mul_left_cancel₀ ha (g₁.trans g₃.symm)) hs with
    ⟨e,f,g,k⟩|⟨e,f,g,k⟩|⟨e,f,g,k⟩
  · exact h.blocked h₀ p q u e f g k
  · exact h.blocked h₀.turn q u p e f g k
  exact h.blocked h₀.turn.turn u p q e f g k

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {m : ℕ} {ι : Type*} {T : Finset ι} {X Y : ι → ℂ}

theorem Expands.twice_five (e : Expands v T X Y) (hv : v 2=1) (hm : Odd m)
    (a : Sample T X Y (2*m) F) : T.card≤5 := by
  by_contra! hc
  have hh : 0<2*m := by have := hm.pos;omega
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<T.card by omega)
  obtain ⟨G,g⟩ := a.chart hm (by omega)
  have hx (j) (hj : j∈T) := e.sign hv hm.pos a hi hj
  have hs := Sign.ne (Polar.half_sign hm.pos (a.hx _ hi))
  have ht (t : ℂ) (ht : Sign t) : (halfClass T Y m t).card≤3 := by
    let S := halfClass T Y m t
    have hu : S⊆T := filter_subset ..
    have hd : Sample S X Y (2*m) F :=
      ⟨a.hi.mono (coe_subset.mpr hu),a.hj.mono (coe_subset.mpr hu),fun _ h => a.hx _ (hu h),
        fun _ h => a.hy _ (hu h),a.proper,a.mixed,fun _ h => a.holds _ (hu h)⟩
    have es : Expands v S X Y := by
      intro j hj
      obtain ⟨c,h₁,h₂,h₃⟩ := e _ (hu hj)
      exact ⟨c,h₁,h₂,fun _ h => h₃ _ (hu h)⟩
    exact es.at_most_three hv hh hd (scale_proper g.moved hs ht.ne)
      (fun j hj => g.transformed (mem_cell.mpr ⟨hu hj,hx _ (hu hj),(mem_filter.mp hj).2⟩))
  have h₁ := ht 1 (Or.inl rfl)
  have h₂ := ht (-1) (Or.inr rfl)
  have h₃ := cut hm.pos a.hy
  have he : ∀ i∈T,∃ k∈T,Y k^m≠Y i^m := by
    intro j hj
    by_contra! hn
    have hs : Sign (Y j^m) := Polar.half_sign hm.pos (a.hy _ hj)
    have hg : halfClass T Y m (Y j^m)=T := filter_true_of_mem hn
    have := ht _ hs
    rw [hg] at this
    omega
  have sep : Set.InjOn (red v ∘ Y) ↑T := by
    intro j hj k hk h
    by_contra hn
    have hl := (red_eq (valroot v hh (a.hy j hj)).le (valroot v hh (a.hy k hk)).le).mp h
    rw [e.separated hv hm.pos a he hj hk hn] at hl
    exact lt_irrefl _ hl
  have hf : Frame v T X Y m :=
    ⟨hm,hv,a.hi,sep,a.hx,a.hy,fun _ h _ h' => e.close (fun _ h => valroot v hh (a.hy _ h)) h h',
      fun _ h _ h' => e.sign hv hm.pos a h' h,⟨F,a.proper,a.holds⟩⟩
  obtain ⟨_,_,hr⟩ := hf.strands (by omega) (by omega)
  exact hr.impossible

end Residue
end HalfFan

end Directions.BandGap.Lift

