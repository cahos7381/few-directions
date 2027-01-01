/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Two.TwoPortion

/-!
# Density losses and scales for nested windows
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.TwoObserver

open Wiring Rank.Projection


variable {P X Y U V : Finset ℂ} {E F : Finset (ℂ × ℂ)} {e f g : ℂ × ℂ}
  {K D C S N A d J b c k L T H R M i j t q l m a s : ℕ} {r : ℤ} {x y u v p w : ℂ}

open Shelves Angles
variable {G : Finset (ℂ × ℂ)}

def Dense (P : Finset ℂ) (d : ℕ) (E : Finset (ℂ × ℂ)) := P.card^2 ≤ d*E.card

def Saves (P : Finset ℂ) (q : ℕ) (E : Finset (ℂ × ℂ)) (A : ℂ × ℂ → Prop) :=
  q*(E.filter fun e => ¬A e).card ≤ P.card^2

theorem Saves.mono {A : ℂ × ℂ → Prop} (h : Saves P q E A) (hs : F ⊆ E) : Saves P q F A :=
  (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ hs))).trans h

theorem Saves.outside (h : q*G.card ≤ P.card^2) (E : Finset (ℂ × ℂ)) :
    Saves P q E (fun e => e ∉ G) := by
  simp only [Saves,not_not]
  apply le_trans _ h
  exact Nat.mul_le_mul_left _ (card_le_card (fun _ he => (mem_filter.mp he).2))

theorem Saves.reverse (h : q*G.card ≤ P.card^2) (E : Finset (ℂ × ℂ)) :
    Saves P q E (fun e => e.swap ∉ G) := by
  simp only [Saves,not_not]
  apply le_trans _ h
  apply Nat.mul_le_mul_left
  exact card_le_card_of_injOn Prod.swap (fun _ he => (mem_filter.mp he).2)
    Prod.swap_injective.injOn

theorem Saves.avoids {A : ℂ × ℂ → Prop} (h : q*(E.filter A).card ≤ P.card^2) :
    Saves P q E (fun e => ¬A e) := by simpa only [Saves,not_not] using h

theorem Dense.select {A B : ℂ × ℂ → Prop} (hd : Dense P d E)
    (ha : Saves P (4*d) E A) (hb : Saves P (4*d) E B) :
    ∃ G ⊆ E, Dense P (2*d) G ∧ ∀ e ∈ G, A e ∧ B e := by
  let G := E.filter fun e => A e ∧ B e
  refine ⟨G,filter_subset _ _,?_,fun _ h => (mem_filter.mp h).2⟩
  have he : E ⊆ G ∪ ((E.filter fun e => ¬A e) ∪ (E.filter fun e => ¬B e)) := by
    intro e h
    by_cases hh : A e
    · by_cases hh' : B e
      · exact mem_union_left _ (mem_filter.mpr ⟨h,hh,hh'⟩)
      exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨h,hh'⟩))
    exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨h,hh⟩))
  have h₁ := hd.trans (Nat.mul_le_mul_left d (((card_le_card he).trans (card_union_le ..)).trans
    (Nat.add_le_add_left (card_union_le ..) _)))
  unfold Saves at ha hb
  unfold Dense
  rw [mul_assoc] at ha hb ⊢
  rw [mul_add,mul_add] at h₁
  omega

theorem saves_calm (hc : Rank.Projection.Clean P) (hs : 0 < S)
    (he : ∀ e ∈ E, Angles.Short P K e) (hk : 0 < K) (q : ℕ) :
    Saves P q E (Calm P K (2*K*q) S) := by
  let C := 2*K*q
  let U := E.filter (Heavy P S C)
  let V := E.filter fun e => Heavy P S C e.swap
  have hu : U.card*C ≤ K*P.card^2 := heavy_charge hc hs
    (fun _ h => he _ (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  have hv : V.card*C ≤ K*P.card^2 := reverse_charge hc hs
    (fun _ h => he _ (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  have h₁ : (E.filter fun e => ¬Calm P K C S e) ⊆ U ∪ V := by
    intro e h
    obtain ⟨hh,hn⟩ := mem_filter.mp h
    by_cases he' : Heavy P S C e
    · exact mem_union_left _ (mem_filter.mpr ⟨hh,he'⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hh,by_contra fun h => hn ⟨he _ hh,he',h⟩⟩)
  apply (Nat.mul_le_mul_left q ((card_le_card h₁).trans (card_union_le ..))).trans
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*K by positivity)
  calc
    _ = U.card*C + V.card*C := by unfold C;ring
    _ ≤ K*P.card^2 + K*P.card^2 := Nat.add_le_add hu hv
    _ = _ := by ring

def control (K d : ℕ) := 2*K*(4*d)

theorem Dense.calm (hd : Dense P d E) (hc : Rank.Projection.Clean P) (hs : 0 < S)
    (ht : 0 < T) (he : ∀ e ∈ E, Angles.Short P K e) (hk : 0 < K) :
    ∃ G ⊆ E, Dense P (2*d) G ∧
      ∀ e ∈ G, Calm P K (control K d) T e ∧ Calm P K (control K d) S e :=
  hd.select (saves_calm hc ht he hk _) (saves_calm hc hs he hk _)

structure Depths (D K d R A M : ℕ) : Prop where
  pos : 0 < A
  tall : A ≤ M
  nested : A ∣ M
  first : ∀ k > 0, 2*(4*(2*d))*(2*(R*k)+1+K)*(D+1) ≤ A*k
  second : ∀ k > 0, 2*(4*(2*d))*(K*(2*(A*k)+1)+K)*(D+1) ≤ M*k

theorem depths (D K d R : ℕ) : ∃ A M, Depths D K d R A M := by
  let q := 2*(4*(2*d))
  let A := q*(2*R+1+K)*(D+1)+1
  let M := A*(q*(K*(2*A+1)+K)*(D+1)+1)
  have ha : 0 < A := Nat.succ_pos _
  refine ⟨A,M,ha,Nat.le_mul_of_pos_right _ (Nat.succ_pos _),dvd_mul_right ..,?_,?_⟩
  · intro k hk
    have h₁ : 2*(R*k)+1+K ≤ (2*R+1+K)*k := by
      rw [add_mul,add_mul,one_mul,mul_assoc]
      have := Nat.le_mul_of_pos_right K hk
      omega
    calc
      _ ≤ q*((2*R+1+K)*k)*(D+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₁)
      _ = (q*(2*R+1+K)*(D+1))*k := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
  intro k hk
  have h₁ : K*(2*(A*k)+1)+K ≤ (K*(2*A+1)+K)*k := by
    calc
      _ ≤ K*(2*(A*k)+k)+K*k := Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.add_le_add_left hk _)) (Nat.le_mul_of_pos_right K hk)
      _ = _ := by ring
  calc
    _ ≤ q*((K*(2*A+1)+K)*k)*(D+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₁)
    _ = (q*(K*(2*A+1)+K)*(D+1))*k := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ ha))

structure Stock (P : Finset ℂ) (E : Finset (ℂ × ℂ)) (R A M k : ℕ) (e : ℂ × ℂ)
    (K : ℕ) : Prop where
  inner : Plentiful P E (A*k) (2*(R*k)+1) e
  outer : Plentiful P E (M*k) (K*(2*(A*k)+1)) e

theorem Dense.stock (hd : Dense P (2*d) E) (hc : Rank.Projection.Clean P)
    (he : ∀ e ∈ E, Angles.Short P K e) (hn : (lines P).card ≤ D*P.card)
    (ha : Depths D K d R A M) (hk : 0 < k) (hm : M*k ≤ P.card) :
    ∃ G ⊆ E, Dense P (2*(2*d)) G ∧ ∀ e ∈ G, Stock P E R A M k e K := by
  have hp := Nat.mul_pos ha.pos hk
  have hh := Nat.mul_le_mul_right k ha.tall
  obtain ⟨G,hg,hd',hx⟩ := hd.select
    (A:=Plentiful P E (A*k) (2*(R*k)+1))
    (B:=Plentiful P E (M*k) (K*(2*(A*k)+1)))
    (plentiful_bound hc he hn hp (hh.trans hm) (ha.first k hk))
    (plentiful_bound hc he hn (hp.trans_le hh) hm (ha.second k hk))
  exact ⟨G,hg,hd',fun _ he => ⟨(hx _ he).1,(hx _ he).2⟩⟩

end Directions.BandGap.Lift.TwoObserver
