/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Heights.FreeHeightEquality

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.Levels.Free

/-! Attain the maximum direction count at every prescribed
multiplicity vector and every admissible positive rank. -/

open Heights

namespace Heights

structure Profile {d : ℕ} (T : Finset Point) (q : Fin d → ℂ) (m : Option (Fin d) → ℕ) : Prop where
  heights : T.image Prod.snd=univ.image (ordinate q)
  sizes : ∀ l, multiplicity T (ordinate q l)=m l

variable {d s r : ℕ} {q : Fin d → ℂ} {m : Option (Fin d) → ℕ} {T : Finset Point}

theorem Profile.count (h : Profile T q m) (hq : Positive q) :
    (T.image Prod.snd).card=d+1 := by
  rw [h.heights,card_image_of_injective _ hq.injective]
  simp

theorem Profile.total (h : Profile T q m) (hq : Positive q) :
    T.card=∑ l, m l := by
  have hu : Set.MapsTo (@Prod.snd ℂ ℂ) ↑T ↑(T.image Prod.snd) :=
    fun _ hx => mem_image_of_mem _ hx
  rw [card_eq_sum_card_fiberwise hu,h.heights,sum_image hq.injective.injOn]
  exact sum_congr rfl fun l _ => h.sizes l

theorem Profile.squares (h : Profile T q m) (hq : Positive q) :
    (∑ y∈T.image Prod.snd,(multiplicity T y)^2)=∑ l,(m l)^2 := by
  rw [h.heights,sum_image hq.injective.injOn]
  exact sum_congr rfl fun l _ => congrArg (·^2) (h.sizes l)

theorem Profile.indicator (h : Profile T q m) (hq : Positive q) (hs : ∑ l, m l=s+1) :
    horizontal T=if d<s then 1 else 0 := by
  simp only [horizontal,h.count hq,h.total hq,hs,Nat.add_lt_add_iff_right]

theorem Profile.upper (h : Profile T q m) (hq : Positive q) (hs : ∑ l, m l=s+1) :
    2*(directions T).card+(∑ l,(m l)^2)≤(s+1)^2+(if d<s then 2 else 0) := by
  have he := total_upper T
  rw [h.squares hq,h.total hq,hs,h.indicator hq hs] at he
  by_cases hl : d<s <;> simpa only [hl,ite_true,ite_false,mul_one,mul_zero] using he

theorem Profile.sharp (h : Profile T q m) (hq : Positive q) (hs : ∑ l, m l=s+1) :
    2*(directions T).card+(∑ l,(m l)^2)=(s+1)^2+(if d<s then 2 else 0) ↔
      DistinctCross T := by
  have he := total_exact T
  rw [h.squares hq,h.total hq,hs,h.indicator hq hs] at he
  by_cases hl : d<s <;> simpa only [hl,ite_true,ite_false,mul_one,mul_zero] using he

end Heights

theorem realize_profile_distinct {d s r : ℕ} (hd : 0<d) {q : Fin d → ℂ}
    (hq : Positive q) (m : Option (Fin d) → ℕ) (hm : ∀ l, 0<m l)
    (hs : ∑ l, m l=s+1) (hr : 0<r) (hr' : r<s) :
    ∃ (T : Finset Point) (p z : Point),
      T.card=s+1 ∧ (T.image Prod.snd).card=d+1 ∧ RealModel.RealTemplate T ∧
      (∀ w∈T, 0<w.2.re) ∧ Full T p z q ∧ ¬Fibres.Flat T ∧ rank T p z q=r ∧
      p=(0,1) ∧ Profile T q m ∧ DistinctCross T ∧
      2*(directions T).card+(∑ l,(m l)^2)=(s+1)^2+(if d<s then 2 else 0) ∧
      ∀ U, Profile U q m → (directions U).card≤(directions T).card := by
  obtain ⟨P,hP⟩ := config (n:=s-1) hd hq m hm (by omega) hr (by omega)
  have hp : Profile P.template q m := ⟨P.heights_eq,fun l => (P.count l).trans (hP l)⟩
  have hc : DistinctCross P.template := fun _ hx _ hy _ hz _ hw => P.unique hx hy hz hw
  have ht := (hp.sharp hq hs).mpr hc
  refine ⟨P.template,Config.first,P.second,P.card.trans (by omega),P.heights_card,P.real,P.pos,
    P.full,P.nonflat hr,P.rank_eq,rfl,hp,hc,ht,?_⟩
  intro U hu
  have hu' := hu.upper hq hs
  omega

end Directions.Critical.ComplexGap.Levels.Free
