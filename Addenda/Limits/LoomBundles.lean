module

public import Addenda.Limits.LoomFields

/-!
Large selected neighborhoods contain complete multipartite subgraphs
at all aligned scales, with the same fixed threshold for all observers.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Observers
variable {P T U V : Finset ℂ} {D n L q b k a i j K M r t s C : ℕ}
    {x y z u v : ℂ} {A B : ℕ → ℂ → Finset ℂ}

def Parts (P : Finset ℂ) (K b : ℕ) (T : Finset ℂ) (s k : ℕ) :=
  ∃ F : ℕ → Finset ℂ, (∀ i < k, F i ⊆ T ∧ K ≤ s*(F i).card) ∧
    ∀ i j, i < j → j < k → ∀ x ∈ F i, ∀ y ∈ F j, meeting P (b*K) ((b+1)*K) x y

theorem parts_zero (P : Finset ℂ) (K b : ℕ) (T : Finset ℂ) (s : ℕ) :
    Parts P K b T s 0 := by
  exact ⟨fun _ => ∅,fun _ h => False.elim (by omega),fun _ _ _ h => False.elim (by omega)⟩

theorem parts_cons (hu : U ⊆ T) (hv : V ⊆ T) (hs : K ≤ s*U.card)
    (he : ∀ x ∈ U, ∀ y ∈ V, meeting P (b*K) ((b+1)*K) x y)
    (h : Parts P K b V t k) : Parts P K b T (s+t) (k+1) := by
  obtain ⟨F,hF,hG⟩ := h
  let G : ℕ → Finset ℂ := fun i => if i=0 then U else F (i-1)
  have h₁ : G 0=U := by simp [G]
  have h₂ (i : ℕ) : G (i+1)=F i := by simp [G]
  refine ⟨G,?_,?_⟩
  · intro i hi
    cases i with
    | zero =>
      rw [h₁]
      exact ⟨hu,hs.trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))⟩
    | succ i =>
      rw [h₂]
      obtain ⟨hi,hc⟩ := hF i (by omega)
      exact ⟨hi.trans hv,hc.trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))⟩
  intro i j hij hj
  cases j with
  | zero => omega
  | succ j =>
    rw [h₂]
    cases i with
    | zero =>
      rw [h₁]
      exact fun _ hx _ hy => he _ hx _ ((hF j (by omega)).1 hy)
    | succ i =>
      rw [h₂]
      exact hG i j (by omega) (by omega)

def NoParts (P : Finset ℂ) (K s k : ℕ) (A : ℕ → ℂ → Finset ℂ) :=
  ∀ b, ∀ x ∈ P, ¬Parts P K b (A b x) s k

theorem no_parts_step (hp : Regular P) (hk : 0 < K) (ha : T.card ≤ K)
    (hg : 0 < k) (hn : ¬Parts P K b T (2*t+s) (k+1)) :
    ∃ V ⊆ T, ¬Parts P K b V s k ∧
      t*(localEdges P K b T).card ≤ K^2+2*t^2*K*V.card := by
  by_cases h : K^2 ≤ t*(localEdges P K b T).card
  · obtain ⟨U,hu,V,hv,h₁,h₂,h₃⟩ := split_local hp hk ha h
    refine ⟨V,hv,fun h => hn (parts_cons hu hv h₁ h₃ h),?_⟩
    have h₄ : (localEdges P K b T).card ≤ K*K := by
      have hs : localEdges P K b T ⊆ T ×ˢ T :=
        fun _ he => mem_product.mpr (mem_filter.mp he).2.2
      exact (card_le_card hs).trans (by rw [card_product];exact Nat.mul_le_mul ha ha)
    linarith only [Nat.mul_le_mul_left t h₄,Nat.mul_le_mul_left (t*K) h₂,Nat.zero_le (K^2)]
  refine ⟨∅,empty_subset _,?_,by omega⟩
  rintro ⟨F,hF,_⟩
  obtain ⟨h₀,h₁⟩ := hF 0 (by omega)
  rw [subset_empty.mp h₀,card_empty,mul_zero] at h₁
  omega

theorem select_parts (hp : Regular P) (hk : 0 < K) (hg : 0 < k) (h : Substars P K A)
    (hn : NoParts P K (2*t+s) (k+1) A) (a : ℕ) :
    ∃ B, Substars P K B ∧ NoParts P K s k B ∧
      t*seams P K a A ≤ a*P.card*K^2+2*t^2*K*selections P a B := by
  have hs (b : ℕ) (x : ℂ) (hx : x ∈ P) :=
    no_parts_step hp hk ((card_le_card (h b x hx)).trans (star_card hp hk hx)) hg (hn b x hx)
  choose! B hB h₀ h₁ using hs
  refine ⟨B,fun b x hx => (hB b x hx).trans (h b x hx),h₀,?_⟩
  have hu (b : ℕ) (_ : b ∈ range a) :
      t*(∑ x ∈ P, (localEdges P K b (A b x)).card) ≤ P.card*K^2 +
        2*t^2*K*(∑ x ∈ P, (B b x).card) := by
    have hv := sum_le_sum (h₁ b)
    rwa [←mul_sum,sum_add_distrib,sum_const_nat (m:=K^2) (fun _ _ => rfl),←mul_sum] at hv
  have hv := sum_le_sum hu
  rw [←mul_sum,sum_add_distrib,sum_const_nat (m:=P.card*K^2) (fun _ _ => rfl),
    card_range,←mul_sum,←Nat.mul_assoc] at hv
  exact hv

theorem force_smaller (hk : 0 < K) (hc : 0 < C) (ht : t=2*(D+1)*C)
    (ha : a*K ≤ (D+1)*P.card)
    (hi : K*P.card^2 ≤ C*seams P K a A)
    (hb : t*seams P K a A ≤ a*P.card*K^2+2*t^2*K*selections P a B) :
    P.card^2 ≤ 2*t^2*selections P a B := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < C*K by positivity)
  subst t
  linarith only [Nat.mul_le_mul_left (C*P.card*K) ha,
    Nat.mul_le_mul_left (2*(D+1)*C) hi,Nat.mul_le_mul_left C hb,
    Nat.zero_le (C*K*D*P.card^2)]

theorem parts_base (hk : 0 < K) (hh : K ≤ P.card)
    (ha : a*K ≤ (D+1)*P.card) (he : P.card^2 ≤ r*selections P a A) :
    ¬NoParts P K (2*r*(D+1)) 1 A := by
  intro hn
  have hb (b : ℕ) (x : ℂ) (hx : x ∈ P) : 2*r*(D+1)*(A b x).card ≤ K := by
    by_contra! h
    apply hn b x hx
    exact ⟨fun _ => A b x,fun _ _ => ⟨Subset.refl _,h.le⟩,fun _ _ h h' => False.elim (by omega)⟩
  have h₀ (b : ℕ) (_ : b ∈ range a) :
      2*r*(D+1)*(∑ x ∈ P, (A b x).card) ≤ P.card*K := by
    have := sum_le_sum (hb b)
    rwa [←mul_sum,sum_const_nat (m:=K) (fun _ _ => rfl)] at this
  have h₁ := sum_le_sum h₀
  rw [←mul_sum,sum_const_nat (m:=P.card*K) (fun _ _ => rfl),card_range] at h₁
  unfold selections at he
  have hp := hk.trans_le hh
  linarith only [h₁,Nat.mul_le_mul_left P.card ha,Nat.mul_le_mul_left (2*(D+1)) he,
    show 0 < (D+1)*P.card^2 by positivity]

theorem rich_substars (hd : 2 ≤ D) (hr : 0 < r) (k : ℕ) :
    ∃ L N s : ℕ, 0 < L ∧ 0 < s ∧ ∀ P : Finset ℂ, Regular P → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬Chief P D →
      ∀ M : ℕ, 0 < M → L*M ≤ P.card → ∀ A, Substars P (L*M) A →
      P.card^2 ≤ r*selections P (periods P.card D (L*M)) A →
      ¬NoParts P (L*M) s (k+1) A := by
  induction k generalizing r with
  | zero =>
    refine ⟨1,1,2*r*(D+1),by decide,by positivity,?_⟩
    intro P _ _ _ _ M hM hh A _ he
    have h₀ : 0 < 1*M := by omega
    exact parts_base h₀ hh (period_range h₀ hh D).2 he
  | succ k ih =>
    obtain ⟨L,N,hl,h₁⟩ := star_density hd hr
    let C := 4*(D+1)*r^2*L
    have hc : 0 < C := by unfold C;positivity
    let t := 2*(D+1)*C
    have ht : 0 < t := by unfold t;positivity
    obtain ⟨L',N',s,hl',hs,h₂⟩ := ih (r:=2*t^2) (by positivity)
    refine ⟨L*L',N+N',2*t+s,by positivity,by positivity,?_⟩
    intro P hp hn hm hh M hM hsize A h he hd'
    let K := L*L'*M
    have hk : 0 < K := by unfold K;positivity
    have h₃ := h₁ P hp (by omega) hm hh (L'*M) (by positivity)
    rw [←mul_assoc] at h₃
    have h₄ := h₂ P hp (by omega) hm hh (L*M) (by positivity)
    rw [←mul_assoc,mul_comm L' L] at h₄
    obtain ⟨B,hB,h₅,h₆⟩ := select_parts hp hk (Nat.succ_pos _) h hd' (periods P.card D K)
    exact h₄ hsize B hB
      (force_smaller hk hc rfl (period_range hk hsize D).2 (h₃ hsize A h he) h₆) h₅

theorem multipartite_substars (hd : 2 ≤ D) (hr : 0 < r) (k : ℕ) :
    ∃ L N s : ℕ, 0 < L ∧ 0 < s ∧ ∀ P : Finset ℂ, Regular P → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬Chief P D →
      ∀ M : ℕ, 0 < M → L*M ≤ P.card → ∀ A, Substars P (L*M) A →
      P.card^2 ≤ r*selections P (periods P.card D (L*M)) A →
      ∃ b, ∃ x ∈ P, Parts P (L*M) b (A b x) s (k+1) := by
  obtain ⟨L,N,s,hl,hs,h⟩ := rich_substars hd hr k
  refine ⟨L,N,s,hl,hs,?_⟩
  intro P hp hn hm hh M hM hsize A hA he
  have := h P hp hn hm hh M hM hsize A hA he
  unfold NoParts at this
  push Not at this
  exact this


end Directions.Wiring.Sectors
