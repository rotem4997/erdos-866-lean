/-
Copyright 2026 Rotem Ashkenazi.
Licensed under the Apache License, Version 2.0.
-/
import FormalConjectures.ErdosProblems.«866»

/-!
# Erdős Problem 866, case $k = 3$

A formal proof that $g_3(N) = 2$ for $N > 4$ [CES75, Theorem 1].

Here $g_3(N)$ is the least $g$ such that every $A \subseteq \{1, \ldots, 2N\}$ with
$\lvert A\rvert \ge N + g$ contains the three sums $b_1 + b_2$, $b_1 + b_3$, $b_2 + b_3$ of some
distinct positive integers $b_1, b_2, b_3$. The definitions `Erdos866.HasPairwiseSums` and
`Erdos866.g` come from `FormalConjectures/ErdosProblems/866.lean` in
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures).

* Upper bound (`hasPairwiseSums_three`): by induction on $N$, following [CES75]. Three elements
  $x < y < z$ of $A$ work exactly when $x + y + z$ is even and $z < x + y$. The base case
  $N = 5$ is checked by `decide`.
* Lower bound (`not_hasPairwiseSums_oddsWithTwo`): the odd numbers together with $2$ have
  $N + 1$ elements and contain no three such sums.

[CES75] S. L. G. Choi, P. Erdős and E. Szemerédi, *Some additive and multiplicative problems
in number theory*, Acta Arith. 27 (1975), 37–50.
-/

namespace Erdos866

/-- Three elements `x < y < z` of `A` with `x + y + z` even and `z < x + y` give three distinct
positive integers whose pairwise sums are `x`, `y`, `z`. -/
theorem hasPairwiseSums_three_of_triple {A : Finset ℕ} {x y z : ℕ} (hx : x ∈ A) (hy : y ∈ A)
    (hz : z ∈ A) (hxy : x < y) (hyz : y < z) (hpar : Even (x + y + z)) (htri : z < x + y) :
    HasPairwiseSums 3 A := by
  obtain ⟨k, hk⟩ := hpar
  refine ⟨![k - z, k - y, k - x], ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
  · intro i
    fin_cases i <;> simp <;> omega
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · rwa [show k - z + (k - y) = x by omega]
    · rwa [show k - z + (k - x) = y by omega]
    · rwa [show k - y + (k - x) = z by omega]

/-- `HasPairwiseSums` is monotone in the set. -/
theorem HasPairwiseSums.mono {k : ℕ} {A B : Finset ℕ} (hAB : A ⊆ B) (h : HasPairwiseSums k A) :
    HasPairwiseSums k B := by
  obtain ⟨b, hinj, hpos, hsum⟩ := h
  exact ⟨b, hinj, hpos, fun i j hij => hAB (hsum i j hij)⟩

/-- The base case `N = 5`, checked by computation. -/
theorem triple_of_five :
    ∀ A ∈ (Finset.Icc 1 10).powerset, 7 ≤ A.card →
      ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x < y ∧ y < z ∧ Even (x + y + z) ∧ z < x + y := by
  decide +kernel

/-- The even numbers in `{1, ..., 2m}`. -/
def evens (m : ℕ) : Finset ℕ := (Finset.Icc 1 m).image (2 * ·)

theorem card_evens (m : ℕ) : (evens m).card = m := by
  rw [evens, Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
  simp

theorem mem_evens {m e : ℕ} : e ∈ evens m ↔ Even e ∧ 1 ≤ e ∧ e ≤ 2 * m := by
  simp only [evens, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
    exact ⟨even_two_mul a, by omega, by omega⟩
  · rintro ⟨⟨a, rfl⟩, h1, h2⟩
    exact ⟨a, ⟨by omega, by omega⟩, by omega⟩

/-- [CES75, Theorem 1]: for `N > 4`, every `A ⊆ {1, ..., 2N}` with `|A| ≥ N + 2` contains three
pairwise sums of distinct positive integers. -/
theorem hasPairwiseSums_three (N : ℕ) (hN : 4 < N) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 (2 * N))
    (hcard : N + 2 ≤ A.card) : HasPairwiseSums 3 A := by
  induction N, hN using Nat.le_induction generalizing A with
  | base =>
    obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hpar, htri⟩ :=
      triple_of_five A (Finset.mem_powerset.2 hA) (by omega)
    exact hasPairwiseSums_three_of_triple hx hy hz hxy hyz hpar htri
  | succ n hn ih =>
    by_cases htop : 2 * n + 1 ∈ A ∧ 2 * n + 2 ∈ A
    · obtain ⟨h1, h2⟩ := htop
      by_cases hodd : ∃ x ∈ A, Odd x ∧ 3 ≤ x ∧ x ≤ 2 * n - 1
      · obtain ⟨x, hx, ⟨c, rfl⟩, hx3, hxn⟩ := hodd
        exact hasPairwiseSums_three_of_triple hx h1 h2 (by omega) (by omega)
          ⟨c + 2 * n + 2, by ring⟩ (by omega)
      · push Not at hodd
        -- Every element of `A` is `1`, `2n + 1`, or even.
        have hsub : A ⊆ insert 1 (insert (2 * n + 1) (evens (n + 1))) := by
          intro a ha
          have := Finset.mem_Icc.1 (hA ha)
          rcases Nat.even_or_odd a with he | ho
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (mem_evens.2 ⟨he, this.1, by omega⟩))
          · have := hodd a ha ho
            by_cases h1' : a = 1
            · simp [h1']
            · by_cases h3 : 3 ≤ a
              · have : 2 * n - 1 < a := by omega
                obtain ⟨c, rfl⟩ := ho
                simp only [Finset.mem_insert]
                right; left; omega
              · obtain ⟨c, rfl⟩ := ho
                omega
        -- Hence `A` contains every even number in range, in particular `4, 6, 8`.
        have hmem : ∀ e ∈ evens (n + 1), e ∈ A := by
          intro e he
          by_contra hne
          have : A ⊆ insert 1 (insert (2 * n + 1) ((evens (n + 1)).erase e)) := by
            intro a ha
            rcases Finset.mem_insert.1 (hsub ha) with h | h
            · simp [h]
            rcases Finset.mem_insert.1 h with h | h
            · simp [h]
            refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
            exact Finset.mem_erase.2 ⟨fun hae => hne (hae ▸ ha), h⟩
          have := (Finset.card_le_card this).trans (Finset.card_insert_le _ _)
          have := this.trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
          rw [Finset.card_erase_of_mem he, card_evens] at this
          omega
        have h4 := hmem 4 (mem_evens.2 ⟨by decide, by omega, by omega⟩)
        have h6 := hmem 6 (mem_evens.2 ⟨by decide, by omega, by omega⟩)
        have h8 := hmem 8 (mem_evens.2 ⟨by decide, by omega, by omega⟩)
        exact hasPairwiseSums_three_of_triple h4 h6 h8 (by omega) (by omega) (by decide)
          (by omega)
    · -- Drop the top two numbers and use the induction hypothesis.
      refine HasPairwiseSums.mono (Finset.filter_subset (· ≤ 2 * n) A) (ih _ ?_ ?_)
      · intro a ha
        have := Finset.mem_filter.1 ha
        have := Finset.mem_Icc.1 (hA this.1)
        exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
      · have hsplit : A ⊆ A.filter (· ≤ 2 * n) ∪ (A.filter (2 * n < ·)) := by
          intro a ha
          by_cases h : a ≤ 2 * n
          · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨ha, h⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨ha, by omega⟩)
        have htop' : (A.filter (2 * n < ·)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          have ha' := Finset.mem_filter.1 ha
          have hb' := Finset.mem_filter.1 hb
          have := Finset.mem_Icc.1 (hA ha'.1)
          have := Finset.mem_Icc.1 (hA hb'.1)
          by_contra hab
          apply htop
          rcases (show a = 2 * n + 1 ∨ a = 2 * n + 2 by omega) with rfl | rfl <;>
            rcases (show b = 2 * n + 1 ∨ b = 2 * n + 2 by omega) with rfl | rfl <;>
            first | omega | exact ⟨ha'.1, hb'.1⟩ | exact ⟨hb'.1, ha'.1⟩
        have := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
        omega

/-- The odd numbers in `{1, ..., 2N}` together with `2`. -/
def oddsWithTwo (N : ℕ) : Finset ℕ := insert 2 ((Finset.range N).image (2 * · + 1))

theorem card_oddsWithTwo (N : ℕ) : (oddsWithTwo N).card = N + 1 := by
  rw [oddsWithTwo, Finset.card_insert_of_notMem, Finset.card_image_of_injective _
    (fun a b h => by simpa using h), Finset.card_range]
  simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
  intro a _; omega

theorem oddsWithTwo_subset (N : ℕ) (hN : 1 ≤ N) : oddsWithTwo N ⊆ Finset.Icc 1 (2 * N) := by
  intro a ha
  simp only [oddsWithTwo, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at ha
  rcases ha with rfl | ⟨c, hc, rfl⟩ <;> simp <;> omega

/-- The sharpness example of [CES75]: the odd numbers together with `2` contain no three pairwise
sums of distinct positive integers. -/
theorem not_hasPairwiseSums_oddsWithTwo (N : ℕ) : ¬ HasPairwiseSums 3 (oddsWithTwo N) := by
  rintro ⟨b, hinj, hpos, h⟩
  have key : ∀ i j : Fin 3, i < j → b i + b j = 2 ∨ (b i + b j) % 2 = 1 := by
    intro i j hij
    have := h i j hij
    simp only [oddsWithTwo, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at this
    rcases this with h2 | ⟨c, _, hc⟩
    · exact Or.inl h2
    · right; omega
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  have h01 : b 0 ≠ b 1 := fun e => absurd (hinj e) (by decide)
  have h02 : b 0 ≠ b 2 := fun e => absurd (hinj e) (by decide)
  have h12 : b 1 ≠ b 2 := fun e => absurd (hinj e) (by decide)
  have k01 := key 0 1 (by decide)
  have k02 := key 0 2 (by decide)
  have k12 := key 1 2 (by decide)
  omega

/-- [CES75, Theorem 1] with its sharpness example: $g_3(N) = 2$ for $N > 4$. -/
theorem erdos_866_three (N : ℕ) (hN : 4 < N) : g 3 N = 2 := by
  apply le_antisymm
  · exact Nat.sInf_le fun A hA hcard => hasPairwiseSums_three N hN A hA hcard
  · refine le_csInf ⟨2, fun A hA hcard => hasPairwiseSums_three N hN A hA hcard⟩ ?_
    intro c hc
    by_contra hlt
    exact not_hasPairwiseSums_oddsWithTwo N
      (hc _ (oddsWithTwo_subset N (by omega)) (by rw [card_oddsWithTwo]; omega))

end Erdos866
