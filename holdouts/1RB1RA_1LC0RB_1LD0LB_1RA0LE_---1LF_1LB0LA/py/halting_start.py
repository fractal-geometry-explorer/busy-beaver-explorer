"""A tape of the machine's own shape, 1^14 0^z with a blank under the head in state B, that halts.

WORD lists z mod 4 for 220 phases.  Each phase is run on the plain machine (no shortcuts) with a small z of
the right remainder, which is enough because the phase depends on z only through z mod 4 (lean/Phase.lean).
From the bonuses found that way the script works out one z for the first phase that makes every later z
have the remainder WORD asks for, and then checks this with exact integers.  Needs about a minute.
"""
WORD = "1311111331313111113331111311133333131111111313113133113311331331131131111333331133113331133331331131311313333313133131131333313331311331331333333333113333333313113113113333331133111113333333331133331133333313113113333311"
TM = "1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA"
RULE = [[row[:3], row[3:]] for row in TM.split("_")]


def phase(prefix, z):
    """Run one phase from `prefix` 0^z, head on the blank to the right, state B.

    Returns (new prefix, new z), or (None, steps) if the machine halts."""
    tape = {i: int(c) for i, c in enumerate(prefix)}
    pos = right = len(prefix) + z          # `right`: the furthest cell the head has reached
    state, steps = 1, 0
    while True:
        rule = RULE[state][tape.get(pos, 0)]
        if rule[0] == "-":
            return None, steps
        tape[pos] = int(rule[0])
        pos += 1 if rule[1] == "R" else -1
        state = "ABCDEF".index(rule[2])
        steps += 1
        if pos > right:
            right = pos
            if state == 1:
                last = max(i for i in tape if tape[i])
                if right - 1 - last >= z:
                    first = min(i for i in tape if tape[i])
                    word = "".join(str(tape.get(i, 0)) for i in range(first, last + 1))
                    return word, right - 1 - last


def main():
    prefix, bonuses, small = "1" * 14, [], 240
    for number, letter in enumerate(WORD, 1):
        z = small + int(letter)
        new, out = phase(prefix, z)
        if new is None:
            print(f"phase {number}: halt (state E reads 0), tried with z = {z}")
            break
        k = z // 4
        bonuses.append(out - (6 * k + (1 if letter == "1" else 7)))
        prefix = new
    assert new is None and number == len(WORD)

    def run(z):
        """Number of phases whose z has the wanted remainder, starting from z."""
        for i, letter in enumerate(WORD):
            if z % 4 != int(letter):
                return i
            if i < len(bonuses):
                z = 6 * (z // 4) + (1 if letter == "1" else 7) + bonuses[i]
        return len(WORD)

    # z mod 4 fixes phase 1; every further binary digit of z fixes one more phase
    z = int(WORD[0])
    for i in range(1, len(WORD)):
        if run(z) <= i:
            z += 2 ** (i + 1)
        assert run(z) > i
    assert z > 10 ** 6 and run(z) == len(WORD)
    print(f"1^14 0^z halts in phase {len(WORD)} for z = {z}")


if __name__ == "__main__":
    main()
