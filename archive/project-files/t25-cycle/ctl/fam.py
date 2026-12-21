# generic classifier: (last m cells read so far (nearest-head side last), length of current period-3 run mod P)
def runlen(m=3,P=6, cap=None):
    def delta(d,x):
        if d=='e':
            if x==0: return None
            return ((x,),0)
        cells,r=d
        cells2=(x,)+cells   # x is nearer the head
        # period-3 continuation: x == cell 3 positions further out
        if len(cells2)>3 and cells2[3]==x: r2=(r+1)%P
        else: r2=0
        return (cells2[:m], r2)
    return delta
