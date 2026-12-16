module

public import HatGuessingFan5

@[expose] public section

/-!
# Proof of the advertised statement

Comparator checks that the theorem below has the same statement as in `Challenge.lean`, and that
the definitions it depends on are the same.
-/

namespace HatGuessingFan5

/-- **The proper hat guessing number of the 5-fan is 7.** -/
theorem properHatGuessingNumber_fan5 : properHatGuessingNumber fan5 = 7 :=
  IsGreatest.csSup_eq ⟨⟨strat, strat_winning⟩, winning_le_7⟩

end HatGuessingFan5
