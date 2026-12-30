module

public import Lift30.Background.Groups.CyclicAuditBuild

/-!
# A closed arithmetic table for small low-direction spectra
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Mask

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M s z offset fuel mask rem : ℕ}
def Few (n m N : ℕ) : Prop :=
  N=m ∧ n≤m ∨ n=6 ∧ m=8 ∧ 8<N ∧ Even N ∨ n=7 ∧ m=10 ∧ N=12

theorem few_only (hn : 5≤n) (hu : n≤7) (hm : m+4≤2*n)
    (ha : LowSpectrum n m 2 N) : Few n m N := by
  unfold Few
  rcases ha with h|⟨he,hc,h⟩|⟨hN,h,k,hh,hk,hv,hr⟩
  · exact Or.inl h
  · rcases h with ⟨he',-⟩|⟨ho,p,hp,hp',hd,-⟩
    · rw [Nat.even_iff] at he'
      exact .inr (.inl ⟨by omega,by omega,by omega,Nat.even_iff.mpr (by omega)⟩)
    rw [Nat.odd_iff] at ho hp'
    have ht := hp.two_le
    rcases show n=5 ∨ n=7 by omega with rfl|rfl
    · have := Nat.le_of_dvd (by decide : 0<5-1) hd
      rw [show p=3 by omega] at hd
      exact False.elim (by revert hd;decide)
    exact .inr (.inr ⟨rfl,by omega,by omega⟩)
  have hl : 3*h≤(2*k-1)*h := Nat.mul_le_mul_right h (by omega : 3≤2*k-1)
  rcases hr with ⟨he,hb⟩|⟨he,hb,hq,hc⟩
  · omega
  rw [Nat.even_iff] at hq
  have hx : h=2 := by
    rcases hc with rfl|⟨d,hf,ho,hd⟩
    · rfl
    by_contra! hne
    have := Nat.le_of_dvd hh hd
    rw [Nat.odd_iff] at ho
    rw [show d=3 by omega,show h=4 by omega] at hd
    exact (by decide : ¬3∣4) hd
  clear hc
  subst h
  exact .inr (.inl ⟨by omega,by omega,by omega,even_iff_two_dvd.mpr hv⟩)

theorem few_build (ha : Few n m N) : LowSpectrum n m 3 N := by
  rcases ha with h|⟨rfl,rfl,hp,he⟩|⟨rfl,rfl,rfl⟩
  · exact .inl h
  · have hv := Nat.even_iff.mp he
    by_cases hh : N=10
    · exact .inr (.inl ⟨hh,rfl,.inl ⟨by decide,by decide⟩⟩)
    exact .inr (.inr ⟨by omega,2,3,by decide,by decide,even_iff_two_dvd.mp he,
      .inr ⟨rfl,rfl,by decide,.inl rfl⟩⟩)
  exact .inr (.inl ⟨rfl,rfl,.inr ⟨by decide,3,by decide,by decide,by decide,by decide⟩⟩)

def Spectrum (n m N : ℕ) : Prop :=
  m+4≤2*n ∧ Few n m N ∨ 2*n≤m+3 ∧ Table n m N

theorem all_only (hn : 5≤n) (hu : n≤7) (ho : Order n m N) : Spectrum n m N := by
  have hp : 0<N := by obtain ⟨P,-,-,h⟩ := ho; exact h.1
  by_cases hm : m+4≤2*n
  · have hg := Complex.isPrimitiveRoot_exp N hp.ne'
    exact .inl ⟨hm,few_only hn hu hm ((low_complete hn le_rfl (by omega) hm hp hg).mp
      ((order_two hn hp hg (.inl hm)).mp ho))⟩
  exact .inr ⟨by omega,(precise hn hu hp (by omega)).mp ho⟩

theorem all_build (hn : 5≤n) (hu : n≤7) (hp : 0<N) (hg : IsPrimitiveRoot g N)
    (hs : Spectrum n m N) : Has g N n m 3 := by
  rcases hs with ⟨hm,h⟩|⟨hm,h⟩
  · exact (low_complete hn (by decide) (by omega) hm hp hg).mpr (few_build h)
  exact build hn hu hp hg hm h

theorem all_orders (hn : 5≤n) (hu : n≤7) : Order n m N ↔ Spectrum n m N := by
  refine ⟨all_only hn hu,fun h => ?_⟩
  have hp : 0<N := by unfold Spectrum Few Table at h;omega
  have hg := Complex.isPrimitiveRoot_exp N hp.ne'
  exact has_exact hn hp hg (all_build hn hu hp hg h)

theorem hole (hn : 5≤n) (hu : n≤7) (hl : 2*n≤m+3) (h : N<M) :
    Order n m N ∧ ¬Order n m M ↔ n=7 ∧ m=20 ∧ N=24 ∧ M=25 := by
  rw [all_orders hn hu,all_orders hn hu]
  unfold Spectrum Table
  refine ⟨fun h' => by omega,?_⟩
  rintro ⟨rfl,rfl,rfl,rfl⟩
  norm_num [show Nat.choose 7 2=21 by decide]

end Turn.Mask

end Directions
