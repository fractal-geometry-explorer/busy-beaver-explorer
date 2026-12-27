// A panel that runs the machine and lists the moments a detector reports.
//   o.id: element id; o.tm, o.mask, o.detect; o.head: column headings; o.row(ev, k): cells (HTML) or null to
//   count the moment without a row; o.presets: [steps]; o.next: steps to search for "next moment"; o.cap: caption.
function PLPanel(o) {
  var root = document.getElementById(o.id), sim, k, shown, busy = null, flag = { stop: false };
  var btn = function (t, cls) { var b = document.createElement('button'); b.type = 'button'; b.innerHTML = t; if (cls) b.className = cls; return b; };
  var ctl = document.createElement('div'); ctl.className = 'controls';
  var bNext = btn('Next moment', 'primary'), bStop = btn('Stop'), bReset = btn('Restart');
  ctl.appendChild(bNext);
  (o.presets || []).forEach(function (n) {
    var b = btn('Run to ' + (n >= 1e6 ? (n / 1e6).toLocaleString('en-US') + ' million' : PL.fmt(n)) + ' steps');
    b.onclick = function () { go(n, false); }; ctl.appendChild(b);
  });
  ctl.appendChild(bStop); ctl.appendChild(bReset);
  var info = document.createElement('span'); info.className = 'small'; ctl.appendChild(info);
  root.appendChild(ctl);
  if (o.cap) { var c = document.createElement('div'); c.className = 'cap'; c.innerHTML = o.cap; root.appendChild(c); }
  var wrap = document.createElement('div'); wrap.style.overflowX = 'auto'; wrap.style.maxHeight = '420px'; wrap.style.overflowY = 'auto';
  var tbl = document.createElement('table'); tbl.className = 'tbl';
  tbl.innerHTML = '<thead><tr>' + o.head.map(function (h) { return '<th>' + h + '</th>'; }).join('') + '</tr></thead><tbody></tbody>';
  wrap.appendChild(tbl); root.appendChild(wrap);
  var body = tbl.tBodies[0];
  function status(extra) {
    info.innerHTML = 'step ' + PL.fmt(sim.n) + ' &middot; ' + PL.fmt(k) + ' moment' + (k === 1 ? '' : 's') +
      (sim.halted ? ' &middot; <b>halted</b>' : '') + (extra ? ' &middot; ' + extra : '');
  }
  function reset() { flag.stop = true; sim = new PL.Sim(o.tm); k = 0; shown = 0; body.innerHTML = ''; busy = null; status(); }
  function add(ev) {
    k++;
    var cells = o.row(ev, k);
    if (cells && shown < (o.maxRows || 500)) {
      var tr = document.createElement('tr'); tr.innerHTML = cells.map(function (c) { return '<td>' + c + '</td>'; }).join('');
      body.appendChild(tr); shown++; wrap.scrollTop = wrap.scrollHeight;
    }
  }
  function go(limit, one) {
    if (busy) return;
    flag = { stop: false }; busy = true; status('running&hellip;');
    PL.drive(sim, limit, o.detect, o.mask, function (ev) { add(ev); return one; },
      function () { status('running&hellip;'); }, function () { busy = null; status(); }, flag);
  }
  bNext.onclick = function () { go(sim.n + (o.next || 1e9), true); };
  bStop.onclick = function () { flag.stop = true; };
  bReset.onclick = function () { reset(); };
  reset();
  if (o.auto) go(o.auto, false);
  return { go: go };
}
