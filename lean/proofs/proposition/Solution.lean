-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Quantum.Information.SingerQuadricQubitDistanceCeiling

private theorem zPair_weight (d : ℕ) (i j : Fin (SingerQuadricBinary.length d))
    (hij : i ≠ j) : SingerQuadricBinary.weight (SingerQuadricBinary.zPair i j) = 2 := by
  have hs : (Finset.univ.filter fun k =>
      (Pi.single i 1 + Pi.single j 1 : Fin (SingerQuadricBinary.length d) → ZMod 2) k ≠ 0) =
      {i, j} := by
    ext k
    by_cases hki : k = i
    · subst k
      simp [hij, Pi.single_apply]
    · by_cases hkj : k = j
      · subst k
        simp [Ne.symm hij, Pi.single_apply]
      · simp [hki, hkj, Pi.single_apply]
  simp only [SingerQuadricBinary.weight, SingerQuadricBinary.zPair, Pi.zero_apply,
    ne_self_iff_false, or_false]
  rw [hs, Finset.card_pair hij]

theorem wishpool_solution : wishpool_target_prop := by
  intro d hd α hα
  have hlen : 1 < SingerQuadricBinary.length d := by
    have hpow : 4 ≤ 2 ^ (d + 1) := by
      calc 4 = 2 ^ 2 := rfl
           _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    unfold SingerQuadricBinary.length
    omega
  have h01 : (0 : Fin (SingerQuadricBinary.length d)) ≠ 1 := by
    intro heq
    have hval := congrArg Fin.val heq
    rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt hlen] at hval
    omega
  obtain ⟨hu, hpairs, hlower⟩ :=
    D5.S3.Quantum.Information.SingerQuadricQubitDistanceCeiling.result d hd α hα
  exact ⟨hu, fun i j hij => (hpairs i j hij).1,
    ⟨(hpairs 0 1 h01).1, (hpairs 0 1 h01).2, zPair_weight d 0 1 h01⟩, hlower⟩
