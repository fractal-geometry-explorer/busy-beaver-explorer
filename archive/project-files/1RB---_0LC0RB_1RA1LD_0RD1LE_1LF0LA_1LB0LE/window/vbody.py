    def V(self, i, n):
        """n visits at cell i."""
        last = None
        while n > 0:
            if i == self.ys: self.M += n; self.arr.append(n); return
            if i > self.ys: raise Peek("V at +%d" % (i - self.ys))
            if self.prof is not None and i != last: self.prof[i] = self.prof.get(i, 0) + n; last = i
            g = self.g
            if g(i) == 1:
                if self.at(i, (1, 1, 0, 0)):                       # R4, doubler
                    self.steps += n * self.c4; self.visits += n; i += 4; n *= 2; continue
                if self.at(i, (1, 1, 0, 1, 1, 0, 0)):                   # R7
                    self.steps += self.c7; self.visits += 1
                    self.V(i + 7, 1)
                    self.put(i, (1, 1, 0, 0, 1, 1, 0)); self.V(i + 4, 1); n -= 1; continue
                raise Halt('window %s at %d' % (''.join(map(str, self.t[i:i + 12])), i))
            if g(i + 1) == 1:                                       # R1 (and the digit 0 = 0110)
                if self.at(i, (0, 1, 1, 0)) and n >= 2:              # digit 0 receiving n: batch R1,R3 pairs
                    k = n // 2; r = n % 2
                    self.steps += k * (self.c1 + self.c3) + r * self.c1; self.visits += n
                    self.put(i, (0, 0, 1, 0) if r else (0, 1, 1, 0)); i += 4; n = k; continue
                self.put(i, (0, 0)); self.steps += self.c1; self.visits += 1; n -= 1; continue
            if g(i + 2) == 0:                                       # R2
                self.put(i, (0, 1, 1)); self.steps += self.c2; self.visits += 1; n -= 1; continue
            if g(i + 3) == 0:                                       # R3 (0010): digit 1 receiving n
                k = (n + 1) // 2; r = n % 2
                self.steps += k * self.c3 + (n - k) * self.c1; self.visits += n
                self.put(i, (0, 1, 1, 0) if r else (0, 0, 1, 0)); i += 4; n = k; continue
            if self.at(i, (0, 0, 1, 1, 0)):                         # R5
                self.put(i, (0, 1, 1, 0, 0)); self.steps += self.c5; self.visits += 1; self.V(i + 5, 1); n -= 1; continue
            if self.at(i, (0, 0, 1, 1, 1, 0, 0)):                   # R6
                self.put(i, (0, 1, 1, 0, 1, 1, 0)); self.steps += self.c6; self.visits += 1; self.V(i + 7, 1); n -= 1; continue
            raise Halt('window %s at %d' % (''.join(map(str, self.t[i:i + 12])), i))

