module

public import Lift30.Background.Orders.PetalSharp

/-!
# The first attainable budget and what equality forces
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Petals

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q R S V W : Finset ℂ} {F L : PlaneMap} {A B C X Y H : Finset ℂˣ}
    {s t d x y z v w : ℂˣ} {a b : ℝ} {g p q u : ℂ}
    {i j k l n h m r N : ℕ}


theorem even_vacancies (hp : Regular P) (i : ℕ) : Even (vacancies P i) := by
  obtain ⟨_,hx⟩ := even_steps hp i
  obtain ⟨_,hy⟩ := even_steps hp (i+1)
  rw [Nat.even_iff,vacancies];omega

theorem Counts.at_most (hc : Counts n m h k r) (hn : 5≤n) (hl : m+5≤2*n)
    (ha : m<N) (hs : h∣N) (hj : n≤k*j) (he : Even j) :
    ∃ P : Finset ℂ, P.card=n ∧ OnEllipse P ∧ Set.InjOn Complex.re ↑P ∧
      (lines P).card=m ∧ vacancies P 0≤j ∧ ExactOrder P N := by
  obtain ⟨l,hl'⟩ := he
  rw [←two_mul] at hl'
  subst j
  exact hc.tight hn hl ha hs hj

theorem Counts.raise (hc : Counts n m h k r) (hn : 5≤n) (hl : m+5≤2*n)
    (hj : n≤k*j) (he : Even j) :
    ∃ P : Finset ℂ, P.card=n ∧ OnEllipse P ∧ Set.InjOn Complex.re ↑P ∧
      (lines P).card=m ∧ vacancies P 0≤j ∧ ¬FitsOrder P m := by
  have ha := Nat.lt_add_of_pos_right (n:=m) hc.1
  obtain ⟨P,hp,hu,hx,hm,hb,ho⟩ := hc.at_most hn hl ha (dvd_add hc.price (dvd_refl _)) hj he
  have := hc.n_le
  exact ⟨P,hp,hu,hx,hm,hb,fun h => ha.not_ge (ho.min (by omega) h)⟩

theorem equality (hn : 5≤P.card) (he : OnEllipse P) (hx : Set.InjOn Complex.re ↑P)
    (hl : (lines P).card+5≤2*P.card) (hf : ¬FitsOrder P (lines P).card)
    (hi : i+1<(lines P).card) (hu : (lines P).card+vacancies P i=2*P.card) :
    Even (vacancies P i) ∧ ∃ k, 2≤k ∧ P.card=k*vacancies P i ∧
      ∃ (F : PlaneMap) (g : ℂ), ‖g‖=1 ∧ Distinct (g^(vacancies P i)) (2*k) ∧
        P.image F=layers g (vacancies P i) k := by
  obtain ⟨h,k,r,hc,-,ha⟩ := jamison_layer_stability hn he hx hl hf
  obtain ⟨-,hh,hs⟩ := ha _ hi
  obtain ⟨hp,hk,hn',-,hm⟩ := hc
  have hv : h=vacancies P i := by omega
  subst h
  exact ⟨even_vacancies ⟨he.general,hx⟩ _,k,hk,by omega,(hs (by omega)).full (by omega) hp⟩

theorem from_equal (hn : 5≤n) (hm : m+5≤2*n) (hu : m+j=2*n)
    (he : Even j) (hk : 2≤k) (hs : n=k*j) (ha : m<N) (hd : j∣N) :
    Realized n m j N := by
  have hm' : m=(2*k-1)*j := by rw [Nat.sub_mul,mul_assoc,←hs,one_mul];omega
  have hc : Counts n m j k 0 := ⟨by omega,hk,by omega,hm',by omega⟩
  obtain ⟨P,hp,hq,hx,hl,hb,ho⟩ := hc.at_most hn hm ha hd hs.le he
  have := hc.n_le
  have hf : ¬FitsOrder P (lines P).card := fun h => ha.not_ge (ho.min (by omega) (hl ▸ h))
  obtain ⟨_,_,_,-,-,h⟩ := jamison_layer_stability (by omega) hq hx (by omega) hf
  have := (h 0 (by omega)).2.1
  exact ⟨P,hp,hq,hx,hl,by omega,ho⟩

end Turn.Petals

end Directions
